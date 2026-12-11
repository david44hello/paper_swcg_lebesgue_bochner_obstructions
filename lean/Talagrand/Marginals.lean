/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Talagrand.Tree
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators
variable (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1≤p)]


local instance : NormedAddCommGroup (EpDual 𝕜 p) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace 𝕜 (EpDual 𝕜 p) := ContinuousLinearMap.toNormedSpace
local instance : Norm (StrongDual 𝕜 (EpDual 𝕜 p)) := ContinuousLinearMap.hasOpNorm

/-- The bidual entries satisfy the same sample bound. A norming functional
on the finite l-p fiber pulls back to the dual of the actual tree space. -/
theorem bidual_sample (S : Sample) (ψ : StrongDual 𝕜 (EpDual 𝕜 p)) :
    ‖WithLp.toLp p (fun i : ↥S.val => ψ (coord 𝕜 p i.val))‖≤‖ψ‖ := by
  classical
  let z : Fiber 𝕜 p S := WithLp.toLp p (fun i : ↥S.val => ψ (coord 𝕜 p i.val))
  obtain ⟨f,bound,atZ⟩ := exists_dual_vector'' 𝕜 z
  let R := (lp.evalCLM 𝕜 (Fiber 𝕜 p) ∞ S).comp (treeSpace 𝕜 p).subtypeL
  have Rn : ‖R‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact lp.norm_apply_le_norm (by simp) x.val S
  let b (i : ↥S.val) : 𝕜 := f (PiLp.single p i 1)
  have rep (x : Fiber 𝕜 p S) : f x=∑ i,b i*x i := by
    have e := (PiLp.basisFun p 𝕜 ↥S.val).sum_repr x
    conv_lhs => rw [←e,map_sum]
    apply sum_congr rfl; intro i _
    rw [map_smul,PiLp.basisFun_repr]; change x i*f _=b i*x i
    rw [mul_comm,PiLp.basisFun_apply]
  have F : f.comp R=∑ i,b i • coord 𝕜 p i.val := by
    ext x
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [rep]; apply sum_congr rfl; intro i _; exact congrArg (b i*·) (coordinate_agrees 𝕜 p S i x).symm
  have val : ψ (f.comp R)=(‖z‖:𝕜) := by rw [←atZ,F,map_sum,rep]; simp only [map_smul,smul_eq_mul]; rfl
  have test := ψ.le_opNorm (f.comp R)
  rw [val,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at test
  have fn := (f.opNorm_comp_le R).trans (mul_le_mul bound Rn (norm_nonneg _) zero_le_one)
  change ‖z‖≤‖ψ‖
  have ψn : 0≤‖ψ‖ := ContinuousLinearMap.opNorm_nonneg ψ
  exact test.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left fn ψn)

def word (n : ℕ) (v : Fin (n+1) → Bool) : Node := ⟨List.ofFn v,by simp⟩

private theorem word_injective (n : ℕ) : Function.Injective (word n) := fun _ _ eq =>
  List.ofFn_injective (congrArg Subtype.val eq)

theorem level_moment (hp : p≠∞) (ψ : StrongDual 𝕜 (EpDual 𝕜 p)) (n : ℕ) :
    ∑ v : Fin (n+1) → Bool, ‖ψ (coord 𝕜 p (word n v))‖^p.toReal ≤ ‖ψ‖^p.toReal := by
  classical
  let A := Finset.univ.image (word n)
  have len (t : Node) (ht : t∈A) : t.val.length=n+1 := by obtain ⟨v,_,rfl⟩ := mem_image.mp ht; simp [word]
  let S : Sample := ⟨A,n+1,by omega,fun t ht => (len t ht).ge, by
    intro t ht u hu eq; apply Subtype.ext
    simpa [List.take_of_length_le ((len t ht).le),List.take_of_length_le ((len u hu).le)] using eq⟩
  have pos := p.toReal_pos_iff_ne_top.mpr hp
  have b := bidual_sample 𝕜 p S ψ
  rw [PiLp.norm_eq_sum pos] at b
  have h := Real.rpow_le_rpow (by positivity) b pos.le
  rw [←Real.rpow_mul (by positivity),one_div_mul_cancel pos.ne',Real.rpow_one] at h
  simp only [PiLp.toLp_apply] at h
  rw [Finset.sum_coe_sort S.val (fun t => ‖ψ (coord 𝕜 p t)‖^p.toReal),show S.val=A from rfl] at h
  simpa only [A,Finset.sum_image (word_injective n).injOn] using h

/-- The uniform level laws concentrate in each finite cylindrical weak-star
neighborhood of zero, including a different bidual test in every coordinate. -/
theorem marginal_concentration (hp : p≠∞) {m : ℕ} (ψ : Fin m → StrongDual 𝕜 (EpDual 𝕜 p))
    (ε : ℝ) (ep : 0<ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun v : Fin (n+1) → Bool => ∃ j,ε≤‖ψ j (coord 𝕜 p (word n v))‖)).card:ℝ)/
        2^(n+1)) atTop (𝓝 0) := by
  classical
  have pp := p.toReal_pos_iff_ne_top.mpr hp
  let B := (∑ j,‖ψ j‖^p.toReal)/ε^p.toReal
  have h (n : ℕ) : ((Finset.univ.filter (fun v : Fin (n+1) → Bool => ∃ j,ε≤‖ψ j (coord 𝕜 p (word n v))‖)).card:ℝ) ≤ B := by
    let A := Finset.univ.filter (fun v : Fin (n+1) → Bool => ∃ j,ε≤‖ψ j (coord 𝕜 p (word n v))‖)
    have term (v : Fin (n+1) → Bool) (hv : v∈A) : ε^p.toReal≤∑ j,‖ψ j (coord 𝕜 p (word n v))‖^p.toReal := by
      obtain ⟨j,hj⟩ := (mem_filter.mp hv).2
      exact (Real.rpow_le_rpow ep.le hj pp.le).trans (single_le_sum (f := fun j => ‖ψ j (coord 𝕜 p (word n v))‖^p.toReal) (fun _ _ => by positivity) (mem_univ j))
    rw [le_div_iff₀ (Real.rpow_pos_of_pos ep _)]
    change A.card*ε^p.toReal≤_
    calc
      _ = ∑ _v∈A,ε^p.toReal := by simp [nsmul_eq_mul]
      _ ≤ ∑ v∈A,∑ j,‖ψ j (coord 𝕜 p (word n v))‖^p.toReal := sum_le_sum term
      _ ≤ ∑ v,∑ j,‖ψ j (coord 𝕜 p (word n v))‖^p.toReal := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))
      _ ≤ _ := by rw [sum_comm]; exact sum_le_sum fun j _ => level_moment 𝕜 p hp _ _
  apply squeeze_zero (fun _ => by positivity) (fun n => div_le_div_of_nonneg_right (h n) (by positivity))
  exact tendsto_const_nhds.div_atTop (by simpa [pow_succ] using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const (by norm_num : (0:ℝ)<2))

end Talagrand
