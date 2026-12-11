/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Bisection
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

open MeasureTheory.Measure
variable {Ω : Type*} [MeasurableSpace Ω]

def finiteAtom (μ : Measure Ω) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ μ A≠0 ∧ μ A≠∞ ∧
    ∀ D : Set Ω,D⊆A → MeasurableSet D → μ D=0 ∨ μ (A \ D)=0

/-- A countable family of finite positive atoms covers the space modulo null
sets. Disjointification only removes null intersections or redundant atoms. -/
def purelyAtomic (μ : Measure Ω) : Prop :=
  ∃ C : Set (Set Ω),C.Countable ∧ (∀ s∈C,finiteAtom μ s) ∧ μ (⋃₀ C)ᶜ=0

theorem atomless_piece (μ : Measure Ω) [SigmaFinite μ] (h : ¬purelyAtomic μ) :
    ∃ B : Set Ω,MeasurableSet B ∧ μ B≠0 ∧ μ B≠∞ ∧
      ∀ S : Set Ω,S⊆B → MeasurableSet S → μ S≠0 →
        ∃ D : Set Ω,D⊆S ∧ MeasurableSet D ∧ μ D≠0 ∧ μ (S \ D)≠0 := by
  classical
  let C := {A : Set Ω | finiteAtom μ A}
  obtain ⟨D,sub,count,cover⟩ := exists_ae_subset_biUnion_countable (μ := μ) (C := C)
    (fun s (hs : finiteAtom μ s) => hs.1)
  have rem : μ (⋃₀ D)ᶜ≠0 := fun hz => h ⟨D,count,fun _ hs => sub hs,hz⟩
  have dm : MeasurableSet (⋃₀ D) := MeasurableSet.sUnion count (fun _ hs => (sub hs).1)
  have ep : ∃ n, μ (spanningSets μ n ∩ (⋃₀ D)ᶜ)≠0 := by
    by_contra! z
    apply rem
    rw [←univ_inter ((⋃₀ D)ᶜ),←iUnion_spanningSets μ,iUnion_inter]
    exact measure_iUnion_null z
  obtain ⟨n,bp⟩ := ep
  let B := spanningSets μ n ∩ (⋃₀ D)ᶜ
  have fin : μ B≠∞ := (lt_of_le_of_lt (measure_mono inter_subset_left) (measure_spanningSets_lt_top μ n)).ne
  refine ⟨B,(measurableSet_spanningSets μ n).inter dm.compl,bp,fin,?_⟩
  intro S sb sm sp
  by_contra! bad
  have atS : finiteAtom μ S := ⟨sm,sp,(lt_of_le_of_lt (measure_mono sb) fin.lt_top).ne,fun A hs am => by
    by_cases z : μ A=0; exact .inl z; exact .inr (bad A hs am z)⟩
  have ae := cover S atS
  apply sp
  have none : ∀ᵐ x ∂μ,x∉S := ae.mono fun x hx hS => (sb hS).2 (hx hS)
  simpa only [ae_iff,Classical.not_not,Set.setOf_mem_eq] using none

theorem normalized_splittable (μ : Measure Ω) (B : Set Ω) (bm : MeasurableSet B)
    (bp : μ B≠0) (bf : μ B≠∞)
    (split : ∀ S : Set Ω,S⊆B → MeasurableSet S → μ S≠0 →
        ∃ D : Set Ω,D⊆S ∧ MeasurableSet D ∧ μ D≠0 ∧ μ (S \ D)≠0) :
    let ν := (μ B)⁻¹ • μ.restrict B
    ∃ hp : IsProbabilityMeasure ν, @splittable Ω _ ν := by
  let ν := (μ B)⁻¹ • μ.restrict B
  have prob : IsProbabilityMeasure ν := ⟨by simp [ν,ENNReal.inv_mul_cancel bp bf]⟩
  letI := prob
  refine ⟨prob,?_⟩; intro S sm sp
  change 0<ν.real S at sp
  have formula (A : Set Ω) (am : MeasurableSet A) : ν A=(μ B)⁻¹*μ (A∩B) := by simp [ν,Measure.restrict_apply am]
  have sn : μ (S∩B)≠0 := by intro z; have eq := formula S sm; rw [z,mul_zero] at eq; simp [measureReal_def,eq] at sp
  obtain ⟨D,ds,dm,dn,comp⟩ := split (S∩B) inter_subset_right (sm.inter bm) sn
  have posD : 0<ν.real D := by
    apply ENNReal.toReal_pos _ (measure_ne_top ν _)
    rw [formula _ dm,inter_eq_left.mpr (ds.trans inter_subset_right)]; exact mul_ne_zero (ENNReal.inv_ne_zero.mpr bf) dn
  have posR : 0<ν.real (S \ D) := by
    have eq : (S \ D)∩B=(S∩B) \ D := by ext; simp; tauto
    apply ENNReal.toReal_pos _ (measure_ne_top ν _)
    rw [formula _ (sm.diff dm),eq]; exact mul_ne_zero (ENNReal.inv_ne_zero.mpr bf) comp
  refine ⟨D,ds.trans inter_subset_left,dm,posD,?_⟩
  rw [measureReal_sdiff (ds.trans inter_subset_left) dm] at posR; linarith

end Talagrand
