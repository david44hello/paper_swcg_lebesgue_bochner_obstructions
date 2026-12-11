/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Models
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

open TopologicalSpace
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem cauchy_of_schur (schur : ∀ x : ℕ → X,weakNull 𝕜 x → Tendsto x atTop (𝓝 0))
    {x : ℕ → X} (w : weakCauchy 𝕜 x) : CauchySeq x := by
  by_contra h; rw [Metric.cauchySeq_iff] at h; push_neg at h
  obtain ⟨ε,hε,h⟩ := h
  choose i hi j hj far using h
  have ti : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have tj : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have nul := schur (fun n => x (i n)-x (j n)) (by
    intro φ
    obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete (w φ)
    simpa [map_sub,Function.comp_def] using (hc.comp ti).sub (hc.comp tj))
  have close := (Metric.tendsto_nhds.mp nul ε hε).exists
  obtain ⟨n,hn⟩ := close
  rw [dist_zero_right,←dist_eq_norm] at hn; exact (not_lt.mpr (far n)) hn

private theorem weak_subsequence [SeparableSpace X] {K : Set X} (hK : weakCompact 𝕜 K)
    {x : ℕ → X} (hx : ∀ n,x n∈K) :
    ∃ g : ℕ → ℕ,StrictMono g ∧ weakCauchy 𝕜 (x ∘ g) := by
  obtain ⟨d,hd⟩ := exists_dense_seq X
  choose φ bd norming using fun n => exists_dual_vector'' 𝕜 (d n)
  let W := toWeakSpace 𝕜 X
  let P : WeakSpace 𝕜 X → ℕ → 𝕜 := fun w n => φ n (W.symm w)
  have cont : Continuous P := continuous_pi fun n => WeakBilin.eval_continuous (topDualPairing 𝕜 X).flip (φ n)
  have sep (u : X) (zero : ∀ n,φ n u=0) : u=0 := by
    by_contra ne
    have up := norm_pos_iff.mpr ne
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hd u (‖u‖/3) (by positivity)
    have e := (φ n).le_opNorm (d n-u); rw [map_sub,zero,sub_zero,norming,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at e
    have t := norm_add_le (u-d n) (d n)
    rw [sub_add_cancel] at t
    rw [dist_eq_norm] at hn
    have q := mul_le_mul_of_nonneg_right (bd n) (norm_nonneg (d n-u))
    rw [one_mul,norm_sub_rev] at q; rw [norm_sub_rev (d n) u] at e
    linarith [norm_sub_rev u (d n)]
  have inj : Function.Injective P := by
    intro a b eq; apply W.symm.injective; apply sub_eq_zero.mp; apply sep
    intro n; rw [map_sub]; exact sub_eq_zero.mpr (congrFun eq n)
  let A := W '' K
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp hK
  let f (a : A) := P a.val
  have emb : Topology.IsEmbedding f :=
    (Continuous.isClosedEmbedding (cont.comp continuous_subtype_val) (inj.comp Subtype.val_injective)).isEmbedding
  let seq (n : ℕ) : A := ⟨W (x n),⟨_,hx n,rfl⟩⟩
  have image := isCompact_range (cont.comp (continuous_subtype_val (p := (·∈A))))
  obtain ⟨_,⟨a,rfl⟩,g,mg,lim⟩ := image.isSeqCompact (fun n => show f (seq n)∈Set.range f from ⟨_,rfl⟩)
  have weak := continuous_subtype_val.continuousAt.tendsto.comp (emb.tendsto_nhds_iff.mpr lim)
  refine ⟨g,mg,?_⟩
  intro ψ
  have ev : Continuous (fun w : WeakSpace 𝕜 X => ψ (W.symm w)) := WeakBilin.eval_continuous (topDualPairing 𝕜 X).flip ψ
  exact (ev.continuousAt.tendsto.comp weak).cauchySeq

private theorem compact_generator [SeparableSpace X] [CompleteSpace X] :
    ∃ G : Set X,IsCompact G ∧ ∀ (K : Set X),
      (∀ x : ℕ → X,(∀ n,x n∈K) → ∃ g : ℕ → ℕ,StrictMono g ∧ CauchySeq (x ∘ g)) →
      ∀ ε : ℝ,0<ε → ∃ n : ℕ, ∀ x∈K,∃ y∈G,‖x-(n:𝕜) • y‖≤ε := by
  classical
  obtain ⟨d,hd⟩ := exists_dense_seq X
  let scale (n : ℕ) := ((n:ℝ)+1)*(1+‖d n‖)
  have sp (n : ℕ) : 0<scale n := by dsimp [scale]; positivity
  let u (n : ℕ) := (((scale n)⁻¹:ℝ):𝕜) • d n
  have lim : Tendsto u atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have inv := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    apply squeeze_zero (fun n => norm_nonneg _) _ inv
    intro n; dsimp [u]; rw [norm_smul,RCLike.norm_ofReal,abs_of_pos (inv_pos.mpr (sp n))]
    dsimp [scale]; field_simp
    nlinarith only [norm_nonneg (d n),Nat.cast_nonneg (α := ℝ) n]
  let D := insert 0 (Set.range u)
  let G := (fun q : ℝ × X => (q.1:𝕜) • q.2) '' (Set.Icc (0:ℝ) 1 ×ˢ D)
  have compG : IsCompact G := (isCompact_Icc.prod lim.isCompact_insert_range).image (by fun_prop)
  refine ⟨G,compG,?_⟩
  intro K seq ε ep; by_contra! bad
  choose x hx miss using bad
  obtain ⟨g,mg,c⟩ := seq x hx
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete c
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hd z (ε/2) (by positivity)
  have far := (mg.tendsto_atTop.comp tendsto_id)
  have big : Tendsto (fun k => (g k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp mg.tendsto_atTop
  obtain ⟨k,close,high⟩ := ((Metric.tendsto_nhds.mp hz (ε/2) (by positivity)).and
    (big.eventually_gt_atTop (scale j))).exists
  let r := scale j/(g k:ℝ)
  have gp : 0<(g k:ℝ) := (sp j).trans high
  have rr : r∈Set.Icc (0:ℝ) 1 := ⟨(div_pos (sp j) gp).le,(div_le_one gp).mpr high.le⟩
  have mem : (r:𝕜) • u j ∈ G := ⟨(r,u j),⟨rr,Set.mem_insert_of_mem _ ⟨j,rfl⟩⟩,rfl⟩
  have e := miss (g k) _ mem
  have factor : (g k:𝕜)*(r:𝕜)*((scale j)⁻¹:ℝ)=1 := by
    have realEq : (g k:ℝ)*r*(scale j)⁻¹=1 := by dsimp [r]; field_simp [(sp j).ne',gp.ne']
    exact_mod_cast realEq
  simp only [u,smul_smul,←mul_assoc,factor,one_smul] at e
  have near := dist_triangle (x (g k)) z (d j)
  change dist (x (g k)) z<ε/2 at close
  rw [dist_eq_norm] at near; linarith [dist_comm z (d j)]

variable (𝕜) in
theorem separable_schur_generators 
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (schur : ∀ x : ℕ → X,weakNull 𝕜 x → Tendsto x atTop (𝓝 0)) :
    generated 𝕜 (weakCompact 𝕜 (E := X)) ∧ generated 𝕜 (condCompact 𝕜 (E := X)) := by
  obtain ⟨G,c,gen⟩ := compact_generator (𝕜 := 𝕜) (X := X)
  have cw : weakCompact 𝕜 G := c.image (toWeakSpaceCLM 𝕜 X).continuous
  have co : condCompact 𝕜 G := fun _ hx => weak_subsequence cw hx
  have seq (K : Set X) (h : condCompact 𝕜 K) (x : ℕ → X) (hx : ∀ n,x n∈K) : ∃ g : ℕ → ℕ,StrictMono g ∧ CauchySeq (x ∘ g) := by
    obtain ⟨g,mg,w⟩ := h x hx
    exact ⟨g,mg,cauchy_of_schur schur w⟩
  exact ⟨⟨G,cw,fun K hk => gen K (seq K (fun _ hx => weak_subsequence hk hx))⟩,
    ⟨G,co,fun K hk => gen K (seq K hk)⟩⟩

end Talagrand
