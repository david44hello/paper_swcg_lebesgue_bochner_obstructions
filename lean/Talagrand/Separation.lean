/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Models
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

open Submodule
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def lowerOne (z : ℕ → X) (a : ℝ) : Prop :=
  ∀ (I : Finset ℕ) (c : ℕ → 𝕜), a*(∑ n∈I,‖c n‖) ≤ ‖∑ n∈I,c n • z n‖

/-- An l1 lower estimate allows arbitrary bounded sign data on a sequence
to be interpolated by a true continuous functional of the ambient space. -/
theorem interpolate {z : ℕ → X} {a : ℝ} (pos : 0<a) (lo : lowerOne (𝕜 := 𝕜) z a)
    (b : ℕ → 𝕜) (bd : ∀ i,‖b i‖≤1) :
    ∃ φ : StrongDual 𝕜 X, ‖φ‖≤a⁻¹ ∧ ∀ i,φ (z i)=b i := by
  classical
  let T := Finsupp.linearCombination 𝕜 z
  let V := Finsupp.linearCombination 𝕜 b
  have base (l : ℕ →₀ 𝕜) : a*(∑ n∈l.support,‖l n‖)≤‖T l‖ := lo _ l
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro l h
    have le := base l; rw [h,norm_zero] at le
    have zero : ∑ n∈l.support,‖l n‖=0 := by
      have nn := sum_nonneg (s := l.support) fun i _ => norm_nonneg (l i)
      exact le_antisymm (nonpos_of_mul_nonpos_right le pos) nn
    ext i; by_cases hi : i∈l.support
    · exact norm_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp zero i hi)
    · simpa using Finsupp.notMem_support_iff.mp hi
  let e := LinearEquiv.ofInjective T inj
  let L := V.comp e.symm.toLinearMap
  have bound (y : LinearMap.range T) : ‖L y‖≤a⁻¹*‖y‖ := by
    obtain ⟨l,rfl⟩ := e.surjective y
    change ‖V (e.symm (e l))‖≤a⁻¹*‖T l‖; rw [e.symm_apply_apply]
    calc
      _ ≤ ∑ i∈l.support,‖l i • b i‖ := norm_sum_le _ _
      _ ≤ ∑ i∈l.support,‖l i‖ := sum_le_sum fun i _ => by rw [norm_smul]; simpa using mul_le_mul_of_nonneg_left (bd i) (norm_nonneg (l i))
      _ ≤ _ := by rw [←div_eq_inv_mul,le_div_iff₀ pos]; simpa [mul_comm] using base l
  let f := L.mkContinuous a⁻¹ bound
  obtain ⟨φ,extn,normEq⟩ := exists_extension_norm_eq (LinearMap.range T) f
  refine ⟨φ,normEq.trans_le (L.mkContinuous_norm_le (by positivity) bound),?_⟩
  intro i; have eq := extn (e (Finsupp.single i 1))
  change φ (T (Finsupp.single i 1))=V (e.symm (e (Finsupp.single i 1))) at eq
  simpa [T,V] using eq

theorem lower_not_cond {z : ℕ → X} {a : ℝ} (pos : 0<a) (lo : lowerOne (𝕜 := 𝕜) z a)
    {G : Set X} (mem : ∀ n,z n∈G) : ¬condCompact 𝕜 G := by
  classical
  intro compact
  obtain ⟨g,mono,cauchy⟩ := compact z mem
  let b (n : ℕ) : 𝕜 := if n∈Set.range (fun i => g (2*i)) then 1 else 0
  obtain ⟨φ,_,hit⟩ := interpolate pos lo b (fun i => by dsimp [b]; split_ifs <;> simp)
  obtain ⟨N,hn⟩ := Metric.cauchySeq_iff.mp (cauchy φ) 1 zero_lt_one
  have t := hn (2*N) (by omega) (2*N+1) (by omega)
  have ne : g (2*N+1) ∉ Set.range (fun i => g (2*i)) := by
    rintro ⟨i,eq⟩; have := mono.injective eq; omega
  change dist (φ (z (g (2*N)))) (φ (z (g (2*N+1))))<1 at t
  rw [hit,hit,show b (g (2*N))=1 from if_pos ⟨N,rfl⟩,show b (g (2*N+1))=0 from if_neg ne] at t; simpa using t

theorem lower_not_weak {z : ℕ → X} {a : ℝ} (pos : 0<a) (lo : lowerOne (𝕜 := 𝕜) z a)
    {G : Set X} (mem : ∀ n,z n∈G) : ¬weakCompact 𝕜 G := by
  classical
  intro compact
  let W := toWeakSpace 𝕜 X
  obtain ⟨_,⟨x,hx,rfl⟩,cluster⟩ := compact.exists_clusterPt (f := map (fun n => W (z n)) atTop)
    (le_principal_iff.mpr (show ∀ᶠ n : ℕ in atTop,W (z n)∈W '' G from Eventually.of_forall fun n => ⟨_,mem n,rfl⟩))
  let T := Finsupp.linearCombination 𝕜 z
  have cl : x∈closure (LinearMap.range T : Set X) := by
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    have closed := ((LinearMap.range T).restrictScalars ℝ).convex.toWeakSpace_closure 𝕜
    have weakmem : W x∈closure (W '' (LinearMap.range T : Set X)) := by
      apply cluster.mem_closure_of_mem
      change ∀ᶠ n : ℕ in atTop,W (z n)∈W '' (LinearMap.range T : Set X)
      apply Eventually.of_forall; intro n
      refine ⟨_,?_,rfl⟩
      exact ⟨Finsupp.single n 1,by simp [T]⟩
    change W '' closure (T.range : Set X)=closure (W '' (T.range : Set X)) at closed
    rw [←closed] at weakmem
    obtain ⟨y,hy,eq⟩ := weakmem; exact W.injective eq ▸ hy
  obtain ⟨_,⟨l,rfl⟩,close⟩ := Metric.mem_closure_iff.mp cl (a/2) (by positivity)
  let b (n : ℕ) : 𝕜 := if n∈l.support then 0 else 1
  obtain ⟨φ,bound,hit⟩ := interpolate pos lo b (fun i => by dsimp [b]; split_ifs <;> simp)
  let eval (w : WeakSpace 𝕜 X) := φ (W.symm w)
  have cont : Continuous eval := WeakBilin.eval_continuous (topDualPairing 𝕜 X).flip φ
  have one : φ x=1 := by
    have ev : ∀ᶠ y in map (fun n => W (z n)) atTop,eval y=1 := by
      change ∀ᶠ n : ℕ in atTop,φ (z n)=1
      filter_upwards [eventually_gt_atTop (l.support.sup id)] with n hn
      have ne : n∉l.support := fun h => (not_le.mpr hn) (Finset.le_sup (f := id) h)
      rw [hit]; exact if_neg ne
    have h := cluster.mem_closure_of_mem {w | eval w=1} ev
    rw [(isClosed_eq cont continuous_const).closure_eq] at h; exact h
  have zero : φ (T l)=0 := by
    simp only [T,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,hit]
    exact sum_eq_zero (fun i hi => by simp [b,hi])
  have test := φ.le_opNorm (x-T l)
  rw [map_sub,one,zero,sub_zero,norm_one] at test
  rw [dist_eq_norm] at close
  have less := mul_lt_mul_of_pos_left close (inv_pos.mpr pos)
  have le := mul_le_mul_of_nonneg_right bound (norm_nonneg (x-T l))
  rw [show a⁻¹*(a/2)=1/2 by field_simp] at less
  linarith

end Talagrand
