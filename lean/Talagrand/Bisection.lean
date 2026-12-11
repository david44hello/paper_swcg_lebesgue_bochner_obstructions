/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Models
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Splitting measurable positive sets, in contrast to a condition only
on the masses of singletons. -/
def splittable : Prop := ∀ S : Set Ω,MeasurableSet S → 0<μ.real S →
  ∃ A : Set Ω,A⊆S ∧ MeasurableSet A ∧ 0<μ.real A ∧ μ.real A<μ.real S

private theorem small_piece (atomless : splittable μ) (S : Set Ω) (meas : MeasurableSet S) (pos : 0<μ.real S)
    (ε : ℝ) (ep : 0<ε) : ∃ A : Set Ω,A⊆S ∧ MeasurableSet A ∧ 0<μ.real A ∧ μ.real A≤ε := by
  have shrink (n : ℕ) : ∃ A : Set Ω,A⊆S ∧ MeasurableSet A ∧ 0<μ.real A ∧ μ.real A≤μ.real S/(2:ℝ)^n := by
    induction n with
    | zero => exact ⟨S,Subset.rfl,meas,pos,by simp⟩
    | succ n ih =>
      obtain ⟨T,sub,mt,pt,b⟩ := ih
      obtain ⟨P,hp,mp,pp,lt⟩ := atomless T mt pt
      have s : μ.real (T \ P)=μ.real T-μ.real P := measureReal_sdiff hp mp
      rw [pow_succ,←div_div]
      by_cases h : μ.real P≤μ.real T/2
      · exact ⟨P,hp.trans sub,mp,pp,by linarith⟩
      · exact ⟨_,Set.sdiff_subset.trans sub,mt.diff mp,by linarith,by linarith⟩
  have lim : Tendsto (fun n : ℕ => μ.real S/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const ep).exists
  obtain ⟨A,sub,m,p,b⟩ := shrink n
  exact ⟨A,sub,m,p,b.trans hn.le⟩

/-- Sierpinski divisibility on an arbitrary measurable space with a finite
atomless measure, used to start the dyadic transfer in Theorem 1.2. -/
theorem exact_submeasure (atomless : splittable μ) (S : Set Ω) (meas : MeasurableSet S)
    (t : ℝ) (non : 0≤t) (bound : t≤μ.real S) :
    ∃ A : Set Ω,A⊆S ∧ MeasurableSet A ∧ μ.real A=t := by
  classical
  let P := {A : Set Ω // A⊆S ∧ MeasurableSet A ∧ μ.real A≤t}
  let mass (A : P) := μ.real A.val
  have step (A : P) : ∃ B : P,A.val⊆B.val ∧ ∀ C : P,A.val⊆C.val → mass C-mass A ≤ 2*(mass B-mass A) := by
    let m := sSup {r : ℝ | ∃ C : P,A.val⊆C.val ∧ r=mass C}
    have bdd : BddAbove {r : ℝ | ∃ C : P,A.val⊆C.val ∧ r=mass C} := ⟨t,by rintro _ ⟨C,_,rfl⟩; exact C.property.2.2⟩
    have below (C : P) (sub : A.val⊆C.val) : mass C≤m := le_csSup bdd ⟨C,sub,rfl⟩
    by_cases eq : m=mass A
    · exact ⟨A,Subset.rfl,fun C sub => by linarith only [below C sub,eq]⟩
    have lt := lt_of_le_of_ne (below A Subset.rfl) (Ne.symm eq)
    obtain ⟨_,⟨B,hB,rfl⟩,large⟩ := exists_lt_of_lt_csSup (s := {r : ℝ | ∃ C : P,A.val⊆C.val ∧ r=mass C})
      ⟨_,A,Subset.rfl,rfl⟩ (show (mass A+m)/2<m by linarith)
    exact ⟨B,hB,fun C sub => by linarith only [below C sub,large]⟩
  let next := fun A : P => (step A).choose
  let A : ℕ → P := Nat.rec ⟨∅,Set.empty_subset _,MeasurableSet.empty,by simpa using non⟩ (fun _ A => next A)
  have inc (n : ℕ) : (A n).val⊆(A (n+1)).val := (step (A n)).choose_spec.1
  have mono := monotone_nat_of_le_succ inc
  let U := ⋃ n,(A n).val
  have sub : U⊆S := iUnion_subset fun n => (A n).property.1
  have mU : MeasurableSet U := MeasurableSet.iUnion fun n => (A n).property.2.1
  have conv' := tendsto_measure_iUnion_atTop (μ := μ) mono
  have conv : Tendsto (fun n => mass (A n)) atTop (𝓝 (μ.real U)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ U)).tendsto.comp conv'
  have le := le_of_tendsto' conv (fun n => (A n).property.2.2)
  refine ⟨U,sub,mU,le_antisymm le ?_⟩; by_contra! lt
  have r : 0<μ.real (S \ U) := by rw [measureReal_sdiff sub mU]; linarith
  obtain ⟨D,dsub,dm,dp,ds⟩ := small_piece μ atomless _ (meas.diff mU) r _ (sub_pos.mpr lt)
  have jump (n : ℕ) : μ.real D≤2*(mass (A (n+1))-mass (A n)) := by
    have un : (A n).val⊆U := subset_iUnion (fun n => (A n).val) n
    have dis : Disjoint (A n).val D := Set.disjoint_left.mpr (fun x hx hd => (dsub hd).2 (un hx))
    have me := measureReal_union (μ := μ) dis dm
    let C : P := ⟨(A n).val∪D,union_subset (A n).property.1 (dsub.trans Set.sdiff_subset),
      (A n).property.2.1.union dm,by rw [me]; linarith only [ds,measureReal_mono (μ := μ) un]⟩
    have e := (step (A n)).choose_spec.2 C subset_union_left
    change μ.real ((A n).val ∪ D)-mass (A n)≤2*(mass (A (n+1))-mass (A n)) at e
    rw [me] at e; dsimp only [mass] at e ⊢; linarith
  have zero : Tendsto (fun n => 2*(mass (A (n+1))-mass (A n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((conv.comp (tendsto_add_atTop_nat 1)).sub conv).const_mul 2)
  exact (not_le.mpr dp) (ge_of_tendsto' zero jump)

end Talagrand
