/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Sampling
public import Talagrand.Escape
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators
variable (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1≤p)]


private theorem diagonal_of_batches {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (h : ℕ → ℕ → X) (α : ℝ) (αp : 0<α)
    (batch_bound : ∀ {N : ℕ},0<N → ∀ {δ : ℝ},0<δ →
      ∃ m : ℕ,∀ (j k : Fin N → ℕ),Function.Injective j → (∀ i,m≤k i) → ∀ c : Fin N → 𝕜,
        (∀ i,‖c i‖≤1) → ‖∑ i,c i • h (j i) (k i)‖ ≤
          (N:ℝ)*(((N:ℝ)⁻¹)^α+(N:ℝ)^2*(2*δ))) :
    ∀ k : ℕ → ℕ,(∀ n,n≤k n) → weakNull 𝕜 (fun n => h n (k n)) := by
  classical
  intro k large φ
  by_contra no
  rw [Metric.tendsto_nhds] at no; push_neg at no
  obtain ⟨ε,ep,freq⟩ := no
  have freq' : ∀ M : ℕ,∃ n>M,ε≤‖φ (h n (k n))‖ := by
    intro M; obtain ⟨n,hn,h⟩ := frequently_atTop.mp freq (M+1)
    exact ⟨n,by omega,by simpa using h⟩
  obtain ⟨g,mg,high⟩ := Nat.exists_strictMono_subsequence freq'
  let C := ‖φ‖+1
  have cp : 0<C := by dsimp [C]; positivity
  have decay : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)^α) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.inv_rpow (Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg _)] using
      (tendsto_rpow_neg_atTop αp).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,NP,sm⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (decay.eventually_lt_const (show 0<ε/(4*C) by positivity))).exists
  have np : (0:ℝ)<N := by exact_mod_cast NP
  let δ := ε/(8*C*(N:ℝ)^2)
  have dp : 0<δ := by dsimp [δ]; positivity
  obtain ⟨m,batch⟩ := batch_bound NP dp
  let j (i : Fin N) := g (i+m)
  have inj : Function.Injective j := by intro i l eq; apply Fin.ext; have := mg.injective eq; omega
  have km (i : Fin N) : m≤k (j i) := by
    have := mg.id_le (i+m); dsimp [j]; exact (Nat.le_add_left m i).trans (this.trans (large _))
  let y (i : Fin N) := h (j i) (k (j i))
  let c (i : Fin N) : 𝕜 := (‖φ (y i)‖:𝕜)/φ (y i)
  have cb (i) : ‖c i‖≤1 := by by_cases z : φ (y i)=0 <;> simp [c,norm_div,z,norm_ne_zero_iff.mpr]
  have sig (i) : c i*φ (y i)=(‖φ (y i)‖:𝕜) := by by_cases z : φ (y i)=0 <;> simp [c,z]
  have val : φ (∑ i,c i • y i)=((∑ i,‖φ (y i)‖:ℝ):𝕜) := by simp only [map_sum,map_smul,smul_eq_mul,sig,RCLike.ofReal_sum]
  have lower := sum_le_sum (s := (univ : Finset (Fin N))) fun i _ => high (i+m)
  change (∑ _i : Fin N,ε)≤∑ i,‖φ (y i)‖ at lower
  simp [nsmul_eq_mul] at lower
  have test := φ.le_opNorm (∑ i,c i • y i)
  rw [val,RCLike.norm_ofReal,abs_of_nonneg (sum_nonneg (fun i _ => norm_nonneg _))] at test
  have upper := batch j (fun i => k (j i)) inj km c cb
  change ‖∑ i,c i • y i‖≤(N:ℝ)*(((N:ℝ)⁻¹)^α+(N:ℝ)^2*(2*δ)) at upper
  let R := ((N:ℝ)⁻¹)^α+(N:ℝ)^2*(2*δ)
  have r : R<ε/C := by
    have eq : (N:ℝ)^2*(2*δ)=ε/(4*C) := by dsimp [δ]; field_simp <;> ring
    dsimp only [R]; rw [eq]
    apply (add_lt_add_of_lt_of_le sm (le_refl (ε/(4*C)))).trans_le
    field_simp <;> linarith only [ep]
  have non : 0≤R := by dsimp [R]; positivity
  have q : (N:ℝ)*ε≤(N:ℝ)*(C*R) := calc
    _ ≤ _ := lower.trans test
    _ ≤ C*((N:ℝ)*R) := mul_le_mul (by dsimp [C]; linarith) upper (norm_nonneg _) cp.le
    _ = _ := by ring
  exact (not_lt_of_ge (le_of_mul_le_mul_left q np)) (by linarith only [(lt_div_iff₀ cp).mp r])

theorem independent_and_aligned (hp : p≠∞) :
    let Y := Lp (EpDual 𝕜 p) 1 (volume.restrict (Set.Icc (0:ℝ) 1))
    ∃ h : ℕ → ℕ → Y,
      (∀ j (I : Finset ℕ) (c : ℕ → 𝕜), ‖∑ k∈I,c k • h j k‖=∑ k∈I,‖c k‖) ∧
      ∀ k : ℕ → ℕ,(∀ n,n≤k n) → weakNull 𝕜 (fun n => h n (k n)) := by
  classical
  refine ⟨row 𝕜 p,aligned 𝕜 p,?_⟩
  exact diagonal_of_batches 𝕜 _ _ (one_div_pos.mpr (p.toReal_pos_iff_ne_top.mpr hp)) (fun {_} hn {_} dp => batch_bound 𝕜 p hp hn dp)

theorem lebesgue_nonembedding (hp : p≠∞) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [CompleteSpace Z] (gen : generated 𝕜 (condCompact 𝕜 (E := Z)) ∨ generated 𝕜 (weakCompact 𝕜 (E := Z))) :
    ¬∃ (J : Lp (EpDual 𝕜 p) 1 (volume.restrict (Set.Icc (0:ℝ) 1)) →L[𝕜] Z) (a : ℝ),
      0<a ∧ ∀ y,a*‖y‖≤‖J y‖ := by
  obtain ⟨h,aligned,diag⟩ := independent_and_aligned 𝕜 p hp
  exact array_nonembedding h (fun j I c => by rw [one_mul,aligned]) diag gen

end Talagrand
