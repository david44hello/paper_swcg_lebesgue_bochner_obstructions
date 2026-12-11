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

def singletonSample (t : Node) : Sample :=
  ⟨{t},1,by decide,by simpa using (show 1≤t.val.length from List.length_pos_iff.mpr t.property),by simp⟩

def coord (t : Node) : EpDual 𝕜 p :=
  ((PiLp.proj p (fun _ : ↥(singletonSample t).val => 𝕜) ⟨t,by simp [singletonSample]⟩).comp
    (lp.evalCLM 𝕜 (Fiber 𝕜 p) ∞ (singletonSample t))).comp (treeSpace 𝕜 p).subtypeL

def pathNode (v : ℕ → Bool) (n : ℕ) : Node :=
  ⟨List.ofFn (fun i : Fin (n+1) => v i),by intro h; have := congrArg List.length h; simp at this⟩

def weakNull {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : ℕ → E) : Prop :=
  ∀ φ : StrongDual 𝕜 E,Tendsto (fun n => φ (x n)) atTop (𝓝 0)

def weakCauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : ℕ → E) : Prop :=
  ∀ φ : StrongDual 𝕜 E,CauchySeq (fun n => φ (x n))

def condCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (K : Set E) : Prop :=
  ∀ x : ℕ → E,(∀ n,x n∈K) → ∃ g : ℕ → ℕ,StrictMono g ∧ weakCauchy 𝕜 (x ∘ g)

def weakCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (K : Set E) : Prop :=
  IsCompact (toWeakSpace 𝕜 E '' K)

def generated {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (C : Set E → Prop) : Prop :=
  ∃ G : Set E,C G ∧ ∀ K : Set E,C K → ∀ ε : ℝ,0<ε → ∃ n : ℕ,
    ∀ x∈K,∃ g∈G,‖x-(n:𝕜) • g‖≤ε

theorem sampled_lp (S : Sample) (x : Ep 𝕜 p) :
    ‖WithLp.toLp p (fun t : ↥S.val => coord 𝕜 p t.val x)‖ ≤ ‖x‖ := by
  sorry

theorem branch_dual_l1 (v : ℕ → Bool) (I : Finset ℕ) (c : ℕ → 𝕜) :
    ‖∑ n∈I,c n • coord 𝕜 p (pathNode v n)‖=∑ n∈I,‖c n‖ := by
  sorry

theorem separable_schur_generators {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (schur : ∀ x : ℕ → X,weakNull 𝕜 x → Tendsto x atTop (𝓝 0)) :
    generated 𝕜 (weakCompact 𝕜 (E := X)) ∧ generated 𝕜 (condCompact 𝕜 (E := X)) := by
  sorry

theorem independent_and_aligned (hp : p≠∞) :
    let Y := Lp (EpDual 𝕜 p) 1 (volume.restrict (Set.Icc (0:ℝ) 1))
    ∃ h : ℕ → ℕ → Y,
      (∀ j (I : Finset ℕ) (c : ℕ → 𝕜), ‖∑ k∈I,c k • h j k‖=∑ k∈I,‖c k‖) ∧
      ∀ k : ℕ → ℕ,(∀ n,n≤k n) → weakNull 𝕜 (fun n => h n (k n)) := by
  sorry

theorem lebesgue_nonembedding (hp : p≠∞) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [CompleteSpace Z] (gen : generated 𝕜 (condCompact 𝕜 (E := Z)) ∨ generated 𝕜 (weakCompact 𝕜 (E := Z))) :
    ¬∃ (J : Lp (EpDual 𝕜 p) 1 (volume.restrict (Set.Icc (0:ℝ) 1)) →L[𝕜] Z) (a : ℝ),
      0<a ∧ ∀ y,a*‖y‖≤‖J y‖ := by
  sorry

end Talagrand

namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

abbrev intervalMeasure := (volume : Measure ℝ).restrict (Set.Icc 0 1)

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def splittable : Prop := ∀ S : Set Ω,MeasurableSet S → 0<μ.real S →
  ∃ A : Set Ω,A⊆S ∧ MeasurableSet A ∧ 0<μ.real A ∧ μ.real A<μ.real S
end

section
variable {Ω : Type*} [MeasurableSpace Ω]

def finiteAtom (μ : Measure Ω) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ μ A≠0 ∧ μ A≠∞ ∧
    ∀ D : Set Ω,D⊆A → MeasurableSet D → μ D=0 ∨ μ (A \ D)=0

def purelyAtomic (μ : Measure Ω) : Prop :=
  ∃ C : Set (Set Ω),C.Countable ∧ (∀ s∈C,finiteAtom μ s) ∧ μ (⋃₀ C)ᶜ=0
end

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
theorem exact_submeasure (atomless : splittable μ) (S : Set Ω) (meas : MeasurableSet S)
    (t : ℝ) (non : 0≤t) (bound : t≤μ.real S) :
    ∃ A : Set Ω,A⊆S ∧ MeasurableSet A ∧ μ.real A=t := by
  sorry
end

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem uniform_coordinate (sp : splittable μ) : ∃ f : Ω → ℝ,MeasurePreserving f μ intervalMeasure := by
  sorry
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
