/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Talagrand.Tree
public import Talagrand.Circle
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators
variable (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1≤p)]


theorem separated_sum (hp : p≠∞) {N : ℕ} (hN : 0<N) (t : Fin N → Node)
    (inj : Function.Injective t) (ad : admissible (Finset.univ.image t))
    (c : Fin N → 𝕜) (bound : ∀ i,‖c i‖≤1) :
    ‖∑ i,c i • coord 𝕜 p (t i)‖≤(N:ℝ)*((N:ℝ)⁻¹)^(1/p.toReal) := by
  classical
  let S : Sample := ⟨univ.image t,ad⟩
  have np : (0:ℝ)<N := by exact_mod_cast hN
  have pp := p.toReal_pos_iff_ne_top.mpr hp
  have p1 : 1≤p.toReal := by simpa using (ENNReal.toReal_mono hp (Fact.out : 1≤p))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let a (i : Fin N) := ‖coord 𝕜 p (t i) x‖
  have h := Real.arith_mean_le_rpow_mean univ (fun _ : Fin N => (N:ℝ)⁻¹) a
    (fun _ _ => (inv_pos.mpr np).le) (by simp [nsmul_eq_mul,np.ne'])
    (fun i _ => norm_nonneg _) p1
  simp only [←mul_sum] at h
  rw [Real.mul_rpow (inv_pos.mpr np).le (sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _))] at h
  have mean := sampled_lp 𝕜 p S x
  rw [PiLp.norm_eq_sum pp] at mean
  have eq : (∑ i : ↥S.val,‖coord 𝕜 p i.val x‖^p.toReal)=∑ i,a i^p.toReal := by
    rw [Finset.sum_coe_sort S.val (fun t : Node => ‖coord 𝕜 p t x‖^p.toReal)]
    dsimp only [S,a]; rw [Finset.sum_image inj.injOn]
  simp only [PiLp.toLp_apply,eq] at mean
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  calc
    _ ≤ ∑ i,‖c i*coord 𝕜 p (t i) x‖ := norm_sum_le _ _
    _ ≤ ∑ i,a i := sum_le_sum fun i _ => by rw [norm_mul]; simpa [a] using mul_le_mul_of_nonneg_right (bound i) (norm_nonneg (coord 𝕜 p (t i) x))
    _ ≤ _ := by
      have e := mul_le_mul_of_nonneg_left mean (Real.rpow_nonneg (inv_pos.mpr np).le (1/p.toReal))
      have m := mul_le_mul_of_nonneg_left (h.trans e) np.le
      rw [←mul_assoc,mul_inv_cancel₀ np.ne',one_mul] at m; exact m.trans_eq (by ring)

abbrev Y := Lp (EpDual 𝕜 p) 1 intervalMeasure

theorem row_mem (j k : ℕ) :
    MemLp (fun x => coord 𝕜 p (pathNode (rowBits j x) k)) 1 intervalMeasure := by
  let node (v : Fin (k+1) → Bool) : Node := ⟨List.ofFn v,by intro e; have := congrArg List.length e; simp at this⟩
  have meas : Measurable (fun x : ℝ => fun i : Fin (k+1) => rowBits j x i) :=
    measurable_pi_iff.mpr fun i => row_measurable j i
  have strong : StronglyMeasurable (fun v : Fin (k+1) → Bool => coord 𝕜 p (node v)) := .of_discrete
  exact MemLp.of_bound (f := fun x : ℝ => coord 𝕜 p (pathNode (rowBits j x) k)) (p := 1) (μ := intervalMeasure) (strong.comp_measurable meas).aestronglyMeasurable 1 (.of_forall fun x => coord_bound 𝕜 p _)

def row (j k : ℕ) : Y 𝕜 p := (row_mem 𝕜 p j k).toLp _

theorem row_eval (j k : ℕ) :
    ⇑(row 𝕜 p j k)=ᵐ[intervalMeasure] fun x => coord 𝕜 p (pathNode (rowBits j x) k) :=
  (row_mem 𝕜 p j k).coeFn_toLp

theorem row_sum_eval {ι : Type*} (I : Finset ι) (j k : ι → ℕ) (c : ι → 𝕜) :
    ⇑(∑ i∈I,c i • row 𝕜 p (j i) (k i))=ᵐ[intervalMeasure]
      fun x => ∑ i∈I,c i • coord 𝕜 p (pathNode (rowBits (j i) x) (k i)) := by
  letI : IsBoundedSMul 𝕜 (EpDual 𝕜 p) := NormedSpace.toIsBoundedSMul (𝕜 := 𝕜) (E := EpDual 𝕜 p)
  apply (Lp.coeFn_finsetSum _ _).trans
  have terms (i : ι) : ⇑(c i • row 𝕜 p (j i) (k i))=ᵐ[intervalMeasure] fun x => c i • coord 𝕜 p (pathNode (rowBits (j i) x) (k i)) := by
    filter_upwards [Lp.coeFn_smul (c i) (row 𝕜 p (j i) (k i)),row_eval 𝕜 p (j i) (k i)] with x h e
    simpa only [h,Pi.smul_apply,e]
  filter_upwards [(Finset.eventually_all (I := I)).mpr (fun i _ => terms i)] with x hx
  simpa only [Finset.sum_apply] using sum_congr rfl hx

theorem aligned (j : ℕ) (I : Finset ℕ) (c : ℕ → 𝕜) :
    ‖∑ k∈I,c k • row 𝕜 p j k‖=∑ k∈I,‖c k‖ := by
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ _x : ℝ, (∑ k∈I,‖c k‖) ∂intervalMeasure := by
      apply integral_congr_ae; filter_upwards [row_sum_eval 𝕜 p I (fun _ => j) id c] with x eq
      simp only [id_eq] at eq; rw [eq]; exact branch_dual_l1 𝕜 p _ I c
    _ = _ := by simp

private def pairSet (i j : ℕ) (δ : ℝ) : Set ℝ :=
  if i=j then ∅ else {x | dist ((2*(i:ℤ)) • (x:UnitAddCircle)) ((2*(j:ℤ)) • (x:UnitAddCircle))≤δ}

theorem batch_bound (hp : p≠∞) {N : ℕ} (hN : 0<N) {δ : ℝ} (dp : 0<δ) :
    ∃ m : ℕ,∀ (j k : Fin N → ℕ),Function.Injective j → (∀ i,m≤k i) → ∀ c : Fin N → 𝕜,
      (∀ i,‖c i‖≤1) → ‖∑ i,c i • row 𝕜 p (j i) (k i)‖ ≤
        (N:ℝ)*(((N:ℝ)⁻¹)^(1/p.toReal)+(N:ℝ)^2*(2*δ)) := by
  classical
  obtain ⟨m,mesh⟩ := code_mesh dp
  refine ⟨m+1,?_⟩; intro j k inj large c hc
  let bad := ⋃ i : Fin N,⋃ l : Fin N,pairSet (j i) (j l) δ
  have meas : MeasurableSet bad := by
    apply MeasurableSet.iUnion; intro i; apply MeasurableSet.iUnion; intro l
    unfold pairSet; split_ifs; exact MeasurableSet.empty
    exact measurableSet_le (by fun_prop) measurable_const
  have bound (i l : ℕ) : intervalMeasure.real (pairSet i l δ)≤2*δ := by
    unfold pairSet; split_ifs with eq
    · simp [dp.le]
    · simpa only [measureReal_def,ENNReal.toReal_ofReal (by positivity : 0≤2*δ)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (rare_pair i l eq δ)
  have badMass : intervalMeasure.real bad ≤ (N:ℝ)^2*(2*δ) := by
    apply (measureReal_iUnion_fintype_le _).trans
    calc
      _ ≤ ∑ i : Fin N,∑ l : Fin N,(2*δ) := sum_le_sum (fun i _ =>
        (measureReal_iUnion_fintype_le _).trans (sum_le_sum (fun l _ => bound _ _)))
      _ = _ := by simp [nsmul_eq_mul]; ring
  let w (x : ℝ) (i : Fin N) := pathNode (rowBits (j i) x) (k i)
  let good := (N:ℝ)*((N:ℝ)⁻¹)^(1/p.toReal)
  have pt (x : ℝ) : ‖∑ i,c i • coord 𝕜 p (w x i)‖ ≤ good+bad.indicator (fun _ => (N:ℝ)) x := by
    by_cases xb : x∈bad
    · rw [Set.indicator_of_mem xb]; apply (norm_sum_le univ (fun i => c i • coord 𝕜 p (w x i))).trans
      have h := sum_le_sum (s := (univ : Finset (Fin N))) fun i _ =>
        (ContinuousLinearMap.opNorm_smul_le (c i) (coord 𝕜 p (w x i))).trans
          (mul_le_mul (hc i) (coord_bound 𝕜 p _) (norm_nonneg _) zero_le_one)
      simp [nsmul_eq_mul] at h; exact h.trans (le_add_of_nonneg_left (by dsimp [good]; positivity))
    · rw [Set.indicator_of_notMem xb,add_zero]
      have dif (i l : Fin N) (eq : (w x i).val.take (m+1)=(w x l).val.take (m+1)) : i=l := by
        by_contra ne; apply xb; apply mem_iUnion.mpr; refine ⟨i,mem_iUnion.mpr ⟨l,?_⟩⟩
        rw [pairSet,if_neg (inj.ne ne)]; apply mesh
        intro h hm
        rw [take_path _ _ _ (by have := large i; omega),take_path _ _ _ (by have := large l; omega)] at eq
        have funEq := List.ofFn_injective eq
        exact congrFun funEq ⟨h,by omega⟩
      have winj : Function.Injective (w x) := fun i l eq => dif i l (eq ▸ rfl)
      apply separated_sum 𝕜 p hp hN (w x) winj _ c hc
      refine ⟨m+1,by omega,?_,?_⟩
      · intro t ht; obtain ⟨i,_,rfl⟩ := mem_image.mp ht; simpa [w,pathNode] using Nat.le_succ_of_le (large i)
      · intro t ht u hu eq; obtain ⟨i,_,rfl⟩ := mem_image.mp ht; obtain ⟨l,_,rfl⟩ := mem_image.mp hu
        rw [dif i l eq]
  have sumInt := L1.integrable_coeFn (∑ i,c i • row 𝕜 p (j i) (k i))
  rw [L1.norm_eq_integral_norm]
  have ind := (integrable_const (μ := intervalMeasure) (N:ℝ)).indicator meas
  apply (integral_mono_ae sumInt.norm ((integrable_const good).add ind) _).trans
  · simp only [Pi.add_apply]; rw [integral_add (integrable_const good) ind,integral_const,integral_indicator meas,setIntegral_const]
    simp only [probReal_univ,one_smul,smul_eq_mul,good]
    nlinarith only [mul_le_mul_of_nonneg_right badMass (Nat.cast_nonneg (α := ℝ) N)]
  · filter_upwards [row_sum_eval 𝕜 p univ j k c] with x eq
    change ‖_‖≤_; rw [eq]; exact pt x

end Talagrand
