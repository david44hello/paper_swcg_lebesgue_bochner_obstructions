/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Marginals
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

/-- The finite-uniform density of an event at a tree level. -/
private def dens (A : Set (Σ n : ℕ, Fin (n+1) → Bool)) (n : ℕ) : ℝ := by
  classical
  exact ((univ.filter (fun w => (⟨n,w⟩ : Σ n : ℕ, Fin (n+1) → Bool) ∈ A)).card:ℝ)/2^(n+1)

private theorem dens_nonneg (A : Set (Σ n : ℕ, Fin (n+1) → Bool)) (n : ℕ) : 0≤dens A n := by
  dsimp [dens]; positivity

private theorem dens_mono {A B : Set (Σ n : ℕ, Fin (n+1) → Bool)} (sub : A⊆B) (n : ℕ) : dens A n≤dens B n := by
  classical
  unfold dens; apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr

private theorem dens_union (A B : Set (Σ n : ℕ, Fin (n+1) → Bool)) (n : ℕ) : dens (A∪B) n≤dens A n+dens B n := by
  classical
  unfold dens; rw [←add_div]; apply div_le_div_of_nonneg_right _ (by positivity)
  have eq : (univ.filter (fun w => (⟨n,w⟩ : Σ n : ℕ, Fin (n+1) → Bool)∈A∪B))=
    (univ.filter (fun w => (⟨n,w⟩ : Σ n : ℕ, Fin (n+1) → Bool)∈A))∪(univ.filter (fun w => (⟨n,w⟩ : Σ n : ℕ, Fin (n+1) → Bool)∈B)) := by ext w; simp
  have cards := (congrArg Finset.card eq).trans_le (card_union_le _ _)
  norm_cast; convert cards using 3 <;> ext w <;> simp

private def typical : Filter (Σ n : ℕ, Fin (n+1) → Bool) where
  sets := {A | Tendsto (dens Aᶜ) atTop (𝓝 0)}
  univ_sets := by
    change Tendsto (dens Set.univᶜ) atTop (𝓝 0)
    rw [Set.compl_univ,show dens ∅=fun _ => 0 by funext n; simp [dens]]
    exact tendsto_const_nhds
  sets_of_superset := fun h s => squeeze_zero (dens_nonneg _) (dens_mono (compl_subset_compl.mpr s)) h
  inter_sets := by
    intro A B h₁ h₂; simp only [Set.mem_setOf_eq,Set.compl_inter] at *
    apply squeeze_zero (dens_nonneg _) (dens_union _ _) (by simpa using h₁.add h₂)

variable (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1≤p)]
local instance : NormedAddCommGroup (EpDual 𝕜 p) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace 𝕜 (EpDual 𝕜 p) := ContinuousLinearMap.toNormedSpace

private theorem typical_weak (hp : p≠∞) :
    Tendsto (fun z : Σ n : ℕ, Fin (n+1) → Bool => toWeakSpace 𝕜 (EpDual 𝕜 p) (coord 𝕜 p (word z.1 z.2)))
      typical (𝓝 0) := by
  classical
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing 𝕜 (EpDual 𝕜 p)).flip _).mpr
  · intro φ
    change Tendsto (fun z : Σ n : ℕ, Fin (n+1) → Bool => φ (coord 𝕜 p (word z.1 z.2))) typical (𝓝 (φ 0))
    rw [map_zero]; apply Metric.tendsto_nhds.mpr; intro ε ep
    change Tendsto _ atTop (𝓝 (0:ℝ))
    have h := marginal_concentration 𝕜 p hp (fun _ : Fin 1 => φ) ε ep
    convert h using 1; ext n; simp [dens,dist_zero_right,not_lt]
  · intro u v e; apply (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr; intro ψ; exact LinearMap.congr_fun e ψ

/-- Bounded-continuous test formulation of Proposition 8.2. The source
of f is the actual closed unit ball of E_p* with its weak topology.
Every continuous test on the weak-star bidual ball restricts here. -/
theorem marginal_law (hp : p≠∞) :
    let W := toWeakSpace 𝕜 (EpDual 𝕜 p)
    let D := {x : WeakSpace 𝕜 (EpDual 𝕜 p) | ‖W.symm x‖≤1}
    let o : D := ⟨0,show ‖(0:EpDual 𝕜 p)‖≤1 by simp⟩
    let c (n : ℕ) (v : Fin (n+1) → Bool) : D := ⟨W (coord 𝕜 p (word n v)),coord_bound 𝕜 p _⟩
    ∀ f : D → ℝ, ContinuousAt f o → ∀ M : ℝ,(∀ x,|f x|≤M) →
      Tendsto (fun n => (∑ v,f (c n v))/2^(n+1)) atTop (𝓝 (f o)) := by
  classical
  dsimp only
  let W := toWeakSpace 𝕜 (EpDual 𝕜 p)
  let D := {x : WeakSpace 𝕜 (EpDual 𝕜 p) | ‖W.symm x‖≤1}
  let o : D := ⟨0,show ‖(0:EpDual 𝕜 p)‖≤1 by simp⟩
  let c (n : ℕ) (v : Fin (n+1) → Bool) : D := ⟨W (coord 𝕜 p (word n v)),coord_bound 𝕜 p _⟩
  intro f cont M bound
  change Tendsto (fun n => (∑ v,f (c n v))/2^(n+1)) atTop (𝓝 (f o))
  have cv : Tendsto (fun z : Σ n : ℕ, Fin (n+1) → Bool => c z.1 z.2) typical (𝓝 o) :=
    tendsto_subtype_rng.mpr (typical_weak 𝕜 p hp)
  have test := cont.tendsto.comp cv
  apply Metric.tendsto_nhds.mpr; intro ε ep
  let A := {z : Σ n : ℕ, Fin (n+1) → Bool | ε/2≤|f (c z.1 z.2)-f o|}
  have thin : Tendsto (dens A) atTop (𝓝 0) := by
    have h := Metric.tendsto_nhds.mp test (ε/2) (half_pos ep)
    change Tendsto (dens _ᶜ) atTop (𝓝 0) at h
    convert h using 2; ext z; simp [A,o,Real.dist_eq,Function.comp_def]
  have zero : Tendsto (fun n => 2*M*dens A n) atTop (𝓝 0) := by simpa using thin.const_mul (2*M)
  filter_upwards [zero.eventually_lt_const (half_pos ep)] with n hn
  let B := univ.filter (fun v => (⟨n,v⟩ : Σ n : ℕ, Fin (n+1) → Bool)∈A)
  have e (v : Fin (n+1) → Bool) : |f (c n v)-f o|≤ε/2+(if v∈B then 2*M else 0) := by
    by_cases h : v∈B
    · rw [if_pos h]; linarith [abs_sub (f (c n v)) (f o),bound (c n v),bound o]
    · have h' : ¬ ε/2≤|f (c n v)-f o| := by simpa [B,A] using h
      rw [if_neg h,add_zero]; exact (lt_of_not_ge h').le
  have eq : (∑ v : Fin (n+1) → Bool, if v∈B then 2*M else 0)=B.card*(2*M) := by
    rw [←sum_filter]; simp [nsmul_eq_mul]
  have full : (Fintype.card (Fin (n+1) → Bool):ℝ)=2^(n+1) := by simp
  have mass : (dens A n)*2^(n+1)=(B.card:ℝ) := div_mul_cancel₀ _ (by positivity)
  have tot := (Finset.abs_sum_le_sum_abs (fun v => f (c n v)-f o) univ).trans (sum_le_sum (fun v _ => e v))
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,eq,full] at tot
  rw [Real.dist_eq,div_sub',abs_div,abs_of_pos (by positivity : (0:ℝ)<2^(n+1)),div_lt_iff₀ (by positivity)]
  · nlinarith only [tot,mul_lt_mul_of_pos_right hn (show 0<(2:ℝ)^(n+1) by positivity),congrArg (fun r : ℝ => 2*M*r) mass]
  · positivity

end Talagrand
