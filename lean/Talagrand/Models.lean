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

end Talagrand
