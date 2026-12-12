/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

abbrev Node := {t : List Bool // t ≠ []}

/-- Select at most one descendant at each prefix of a single positive level. -/
def admissible (S : Finset Node) : Prop :=
  ∃ n : ℕ, 0<n ∧ (∀ t∈S,n≤t.val.length) ∧ Set.InjOn (fun t : Node => t.val.take n) (S : Set Node)

abbrev Sample := {S : Finset Node // admissible S}
abbrev Fiber (𝕜 : Type*) (p : ℝ≥0∞) (S : Sample) := PiLp p (fun _ : ↥S.val => 𝕜)
abbrev Ambient (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1≤p)] := lp (Fiber 𝕜 p) ∞

variable (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1≤p)]

def col (t : Node) : Ambient 𝕜 p :=
  ⟨fun S => if h : t∈S.val then PiLp.single p (⟨t,h⟩ : ↥S.val) (1:𝕜) else 0,
    memℓp_infty ⟨1,by rintro _ ⟨S,rfl⟩; dsimp only; split_ifs <;> simp⟩⟩

/-- Completion of the finite columns in the supremum of the sampled level norms. -/
def treeSpace : Submodule 𝕜 (Ambient 𝕜 p) := (Submodule.span 𝕜 (Set.range (col 𝕜 p))).topologicalClosure

abbrev Ep := ↥(treeSpace 𝕜 p)
abbrev EpDual := StrongDual 𝕜 (Ep 𝕜 p)

def weakCauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : ℕ → E) : Prop :=
  ∀ φ : StrongDual 𝕜 E,CauchySeq (fun n => φ (x n))

def condCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (K : Set E) : Prop :=
  ∀ x : ℕ → E,(∀ n,x n∈K) → ∃ g : ℕ → ℕ,StrictMono g ∧ weakCauchy 𝕜 (x ∘ g)

def weakCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (K : Set E) : Prop :=
  IsCompact (toWeakSpace 𝕜 E '' K)

def generated {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (C : Set E → Prop) : Prop :=
  ∃ G : Set E,C G ∧ ∀ K : Set E,C K → ∀ ε : ℝ,0<ε → ∃ n : ℕ,
    ∀ x∈K,∃ g∈G,‖x-(n:𝕜) • g‖≤ε

end Talagrand

namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

section
variable {Ω : Type*} [MeasurableSpace Ω]

def finiteAtom (μ : Measure Ω) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ μ A≠0 ∧ μ A≠∞ ∧
    ∀ D : Set Ω,D⊆A → MeasurableSet D → μ D=0 ∨ μ (A \ D)=0

def purelyAtomic (μ : Measure Ω) : Prop :=
  ∃ C : Set (Set Ω),C.Countable ∧ (∀ s∈C,finiteAtom μ s) ∧ μ (⋃₀ C)ᶜ=0
end

section
variable {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [NormedAddCommGroup X] (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (p : ℝ≥0∞) [Fact (1≤p)]
theorem sigma_finite_nonembedding {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (hp : p≠∞) (μ : Measure Ω) [SigmaFinite μ] (nonAtomicPart : ¬purelyAtomic μ)
    (gen : generated 𝕜 (condCompact 𝕜 (E := Z)) ∨ generated 𝕜 (weakCompact 𝕜 (E := Z))) :
    ¬∃ (J : Lp (EpDual 𝕜 p) 1 μ →L[𝕜] Z) (a : ℝ),0<a ∧ ∀ y,a*‖y‖≤‖J y‖ := by
  sorry
end

end Talagrand
