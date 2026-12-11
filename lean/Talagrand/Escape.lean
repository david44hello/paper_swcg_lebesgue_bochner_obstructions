/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Separation
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

open Submodule
variable {𝕜 : Type*} [RCLike 𝕜] {X Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

theorem lower_reindex {h : ℕ → X} {a : ℝ} (lo : lowerOne (𝕜 := 𝕜) h a) (f : ℕ → ℕ) (inj : Function.Injective f) :
    lowerOne (𝕜 := 𝕜) (h ∘ f) a := by
  classical
  intro I c
  have t := lo (I.image f) (Function.extend f c (fun _ => 0))
  simpa only [Finset.sum_image inj.injOn,Function.Injective.extend_apply inj,Function.comp_apply] using t

theorem weakNull_compacts {x : ℕ → X} (h : weakNull 𝕜 x) :
    weakCompact 𝕜 (insert 0 (Set.range x)) ∧ condCompact 𝕜 (insert 0 (Set.range x)) := by
  classical
  let W := toWeakSpace 𝕜 X
  have t : Tendsto (fun n => W (x n)) atTop (𝓝 (W 0)) := by
    apply (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing 𝕜 X).flip _).mpr
    · intro φ; change Tendsto (fun i => φ (x i)) atTop (𝓝 (φ 0)); simpa using h φ
    · intro u v e; apply (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr
      intro φ; exact LinearMap.congr_fun e φ
  constructor
  · unfold weakCompact; rw [Set.image_insert_eq,←Set.range_comp]; exact t.isCompact_insert_range
  · intro y hy
    by_cases rep : ∃ z : X,∀ N : ℕ,∃ n>N,y n=z
    · obtain ⟨z,seq⟩ := rep; obtain ⟨g,mg,eq⟩ := Nat.exists_strictMono_subsequence seq
      refine ⟨g,mg,fun φ => ?_⟩
      simpa [Function.comp_def,eq] using (cauchySeq_const (x := φ z))
    push_neg at rep
    refine ⟨id,strictMono_id,fun φ => ?_⟩
    apply Filter.Tendsto.cauchySeq (x := 0)
    apply Metric.tendsto_nhds.mpr; intro ε ep
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (h φ) ε ep)
    have later (z : X) : ∀ᶠ n : ℕ in atTop,y n≠z := by
      obtain ⟨k,hk⟩ := rep z; exact (eventually_gt_atTop k).mono (fun n hn => hk n hn)
    filter_upwards [Finset.eventually_all (I := Finset.range N) |>.mpr (fun i _ => later (x i))] with n ne
    rcases Set.mem_insert_iff.mp (hy n) with eq|⟨i,eq⟩
    · simpa [Function.comp_def,eq] using ep
    · have ni : N ≤ i := by by_contra! hlt; exact ne i (Finset.mem_range.mpr hlt) eq.symm
      simpa [Function.comp_def,←eq] using hN i ni

/-- Diagonal escape. Each chain excludes one generator dilation; the
selected diagonal must nevertheless extend to a weakly compact set. -/
theorem array_nonembedding (h : ℕ → ℕ → X)
    (chain : ∀ j,lowerOne (𝕜 := 𝕜) (h j) 1)
    (diag : ∀ k : ℕ → ℕ,(∀ n,n≤k n) → weakNull 𝕜 (fun n => h n (k n)))
    (gen : generated 𝕜 (condCompact 𝕜 (E := Z)) ∨ generated 𝕜 (weakCompact 𝕜 (E := Z))) :
    ¬∃ (J : X →L[𝕜] Z) (a : ℝ),0<a ∧ ∀ y,a*‖y‖≤‖J y‖ := by
  classical
  rintro ⟨J,a,ap,low⟩
  obtain ⟨G,good,absorb⟩ : ∃ G : Set Z,(condCompact 𝕜 G ∨ weakCompact 𝕜 G) ∧
      ∀ K : Set Z,weakCompact 𝕜 K → condCompact 𝕜 K → ∀ ε : ℝ,0<ε → ∃ n : ℕ,∀ x∈K,∃ g∈G,‖x-(n:𝕜) • g‖≤ε := by
    rcases gen with ⟨G,co,H⟩|⟨G,c,H⟩
    · exact ⟨G,.inl co,fun K _ hk => H K hk⟩
    · exact ⟨G,.inr c,fun K hk _ => H K hk⟩
  have escape (n : ℕ) : ∃ k : ℕ,n≤k ∧ ∀ g∈G,a/2<‖J (h n k)-(n:𝕜) • g‖ := by
    by_contra! bad
    choose g mem dist using fun k => bad (k+n) (by omega)
    let y (k : ℕ) := h n (k+n)
    have C : lowerOne (𝕜 := 𝕜) y 1 := lower_reindex (chain n) (fun k => k+n) (by intro i j eq; exact Nat.add_right_cancel eq)
    have upper (I : Finset ℕ) (c : ℕ → 𝕜) :
        ‖∑ i∈I,c i • (J (y i)-(n:𝕜) • g i)‖ ≤ (a/2)*(∑ i∈I,‖c i‖) := by
      apply (norm_sum_le _ _).trans; rw [mul_sum]; apply sum_le_sum
      intro i _; rw [norm_smul,mul_comm (a/2)]; exact mul_le_mul_of_nonneg_left (dist i) (norm_nonneg _)
    have lowerG : lowerOne (𝕜 := 𝕜) g (a/(2*((n:ℝ)+1))) := by
      intro I c
      have L := mul_le_mul_of_nonneg_left (C I c) ap.le
      have LL := low (∑ i∈I,c i • y i)
      rw [map_sum] at LL
      have U := upper I c
      have scal (i) : c i • ((n:𝕜) • g i)=(n:𝕜) • (c i • g i) := smul_comm .. 
      simp only [smul_sub,scal,sum_sub_distrib,←Finset.smul_sum] at U
      have tr := norm_add_le ((∑ i∈I,c i • J (y i))-(n:𝕜) • (∑ i∈I,c i • g i)) ((n:𝕜) • (∑ i∈I,c i • g i))
      simp only [sub_add_cancel,norm_smul,RCLike.norm_natCast] at tr
      simp only [map_smul] at LL
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith only [L,LL,U,tr,norm_nonneg (∑ i∈I,c i • g i)]
    rcases good with co|wc
    · exact lower_not_cond (by positivity) lowerG mem co
    · exact lower_not_weak (by positivity) lowerG mem wc
  choose k large miss using escape
  let z (n : ℕ) := J (h n (k n))
  have null : weakNull 𝕜 z := fun φ => diag k large (φ.comp J)
  obtain ⟨weak,cond⟩ := weakNull_compacts null
  obtain ⟨n,cover⟩ := absorb _ weak cond (a/2) (by positivity)
  obtain ⟨g,hg,d⟩ := cover (z n) (Set.mem_insert_of_mem _ ⟨n,rfl⟩)
  exact (not_lt_of_ge d) (miss n g hg)

end Talagrand
