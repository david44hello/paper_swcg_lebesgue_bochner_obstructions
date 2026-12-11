/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Atomic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

open scoped Function
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Equivalent disjoint formulation of pure atomicity, allowing null cells.
The countable union of all null cells is null. -/
theorem purelyAtomic_iff_disjoint (μ : Measure Ω) :
    purelyAtomic μ ↔ ∃ A : ℕ → Set Ω, Pairwise (Disjoint on A) ∧
      (∀ n,MeasurableSet (A n) ∧ (μ (A n)=0 ∨ finiteAtom μ (A n))) ∧ μ (⋃ n,A n)ᶜ=0 := by
  classical
  constructor
  · rintro ⟨C,hc,atoms,full⟩
    rcases C.eq_empty_or_nonempty with rfl|non
    · refine ⟨fun _ => ∅,fun _ _ _ => disjoint_bot_left,by simp,?_⟩; simpa using full
    obtain ⟨F,rfl⟩ := hc.exists_eq_range non
    have atF (n : ℕ) := atoms _ (Set.mem_range_self n)
    refine ⟨disjointed F,disjoint_disjointed F,?_,by simpa [iUnion_disjointed] using full⟩
    intro n
    have meas : MeasurableSet (disjointed F n) := MeasurableSet.disjointed (fun j => (atF j).1) n
    refine ⟨meas,?_⟩
    by_cases z : μ (disjointed F n)=0; exact .inl z
    refine .inr ⟨meas,z,(lt_of_le_of_lt (measure_mono (disjointed_le F n)) (atF n).2.2.1.lt_top).ne,?_⟩
    intro D sub dm
    rcases (atF n).2.2.2 D (sub.trans (disjointed_le F n)) dm with h|h
    · exact .inl h
    · exact .inr (measure_mono_null (Set.sdiff_subset_sdiff_left (disjointed_le F n)) h)
  · rintro ⟨A,_,cells,full⟩
    let C := A '' {n | finiteAtom μ (A n)}
    refine ⟨C,(Set.to_countable _).image _,by rintro _ ⟨n,h,rfl⟩; exact h,?_⟩
    have ae (n : ℕ) : ∀ᵐ x ∂μ,x∈A n → x∈⋃₀ C := by
      rcases (cells n).2 with z|atn
      · have out : ∀ᵐ x ∂μ,x∉A n := by simpa only [ae_iff,Classical.not_not,Set.setOf_mem_eq] using z
        exact out.mono (fun x hx h => (hx h).elim)
      · exact .of_forall fun x hx => Set.mem_sUnion.mpr ⟨A n,⟨n,atn,rfl⟩,hx⟩
    have all : ∀ᵐ x ∂μ,x∈⋃ n,A n := by rw [ae_iff]; exact full
    have yes : ∀ᵐ x ∂μ,x∈⋃₀ C := by
      filter_upwards [all,ae_all_iff.mpr ae] with x h inc; obtain ⟨n,hn⟩ := mem_iUnion.mp h; exact inc n hn
    exact ae_iff.mp yes

end Talagrand
