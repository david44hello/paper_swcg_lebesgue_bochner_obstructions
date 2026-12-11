/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Uniform
public import Talagrand.Atomic
public import Talagrand.Obstruction
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

open MeasureTheory.Measure
variable {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [NormedAddCommGroup X]
variable (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X]

/-- Zero extension from a normalized restriction, including the exact
L¹ dilation. The same carrier Ω is used throughout, modulo each measure. -/
theorem local_extension (μ : Measure Ω) (B : Set Ω) (bm : MeasurableSet B) (bp : μ B≠0) (bf : μ B≠∞) :
    let ν := (μ B)⁻¹ • μ.restrict B
    ∃ T : Lp X 1 ν →L[𝕜] Lp X 1 μ,∀ x,‖T x‖=(μ B).toReal*‖x‖ := by
  classical
  let ν := (μ B)⁻¹ • μ.restrict B
  have back : μ.restrict B=μ B • ν := by dsimp [ν]; rw [smul_smul,ENNReal.mul_inv_cancel bp bf,one_smul]
  have extMem (x : Lp X 1 ν) : MemLp (B.indicator (⇑x)) 1 μ := by
    rw [memLp_indicator_iff_restrict bm.nullMeasurableSet,back]; exact (Lp.memLp x).smul_measure bf
  let T (x : Lp X 1 ν) := (extMem x).toLp _
  have coeT (x : Lp X 1 ν) : ⇑(T x)=ᵐ[μ] B.indicator (⇑x) := (extMem x).coeFn_toLp
  have onB {P : Ω → Prop} (h : ∀ᵐ x ∂ν,P x) : ∀ᵐ x ∂μ,x∈B → P x := by
    apply (ae_restrict_iff' bm).mp; rw [back]; exact ae_smul_measure h _
  let L : Lp X 1 ν →ₗ[𝕜] Lp X 1 μ :=
    { toFun := T
      map_add' := by
        intro x y; apply Lp.ext; filter_upwards [coeT (x+y),Lp.coeFn_add (T x) (T y),coeT x,coeT y,onB (Lp.coeFn_add x y)] with t hs ht hx hy hb
        rw [hs,ht,Pi.add_apply,hx,hy]; by_cases h : t∈B
        · simp only [Set.indicator_of_mem h]; exact hb h
        · simp [h]
      map_smul' := by
        intro c x; apply Lp.ext; filter_upwards [coeT (c • x),Lp.coeFn_smul c (T x),coeT x,onB (Lp.coeFn_smul c x)] with t hs ht hx hb
        simp only [RingHom.id_apply] at *; rw [hs,ht,Pi.smul_apply,hx]; by_cases h : t∈B
        · simp only [Set.indicator_of_mem h]; exact hb h
        · simp [h] }
  have normEq (x : Lp X 1 ν) : ‖L x‖=(μ B).toReal*‖x‖ := by
    change ‖(extMem x).toLp _‖=_
    rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict bm.nullMeasurableSet,back,eLpNorm_one_smul_measure,ENNReal.toReal_mul,Lp.norm_def]
  exact ⟨L.mkContinuous _ (fun x => (normEq x).le),normEq⟩

variable (p : ℝ≥0∞) [Fact (1≤p)]

/-- The necessary, non-purely-atomic direction of Theorem 1.2, including
arbitrary sigma-finite spaces with no separability assumption on the algebra. -/
theorem sigma_finite_nonembedding {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (hp : p≠∞) (μ : Measure Ω) [SigmaFinite μ] (nonAtomicPart : ¬purelyAtomic μ)
    (gen : generated 𝕜 (condCompact 𝕜 (E := Z)) ∨ generated 𝕜 (weakCompact 𝕜 (E := Z))) :
    ¬∃ (J : Lp (EpDual 𝕜 p) 1 μ →L[𝕜] Z) (a : ℝ),0<a ∧ ∀ y,a*‖y‖≤‖J y‖ := by
  classical
  rintro ⟨J,a,ap,low⟩
  obtain ⟨B,bm,bp,bf,sp⟩ := atomless_piece μ nonAtomicPart
  let ν := (μ B)⁻¹ • μ.restrict B
  obtain ⟨prob,split⟩ := normalized_splittable μ B bm bp bf sp
  letI : IsProbabilityMeasure ν := prob
  obtain ⟨f,unif⟩ := uniform_coordinate split
  let U : Y 𝕜 p →ₗᵢ[𝕜] Lp (EpDual 𝕜 p) 1 ν := Lp.compMeasurePreservingₗᵢ 𝕜 f unif
  obtain ⟨T,scale⟩ := local_extension (X := EpDual 𝕜 p) 𝕜 μ B bm bp bf
  apply lebesgue_nonembedding 𝕜 p hp gen
  refine ⟨J.comp (T.comp U.toContinuousLinearMap),a*(μ B).toReal,mul_pos ap (ENNReal.toReal_pos bp bf),?_⟩
  intro x; have e := low (T (U x))
  rw [scale,U.norm_map] at e; change a*(μ B).toReal*‖x‖≤‖J (T (U x))‖; rwa [mul_assoc]

end Talagrand
