/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Models
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators
variable (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1≤p)]


def basis (t : Node) : Ep 𝕜 p := ⟨col 𝕜 p t,Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_,rfl⟩)⟩

private def testEval (S : Sample) (i : ↥S.val) : Ambient 𝕜 p →L[𝕜] 𝕜 :=
  (PiLp.proj p (fun _ : ↥S.val => 𝕜) i).comp (lp.evalCLM 𝕜 (Fiber 𝕜 p) ∞ S)

theorem col_apply (t : Node) (S : Sample) (i : ↥S.val) :
    (col 𝕜 p t S) i = if i.val=t then 1 else 0 := by
  change (if h : t∈S.val then (PiLp.single p (⟨t,h⟩ : ↥S.val) (1:𝕜) : Fiber 𝕜 p S) else 0) i=_
  by_cases h : t∈S.val
  · rw [dif_pos h]; by_cases e : i.val=t
    · have z : i=⟨t,h⟩ := Subtype.ext e
      simp [z]
    · rw [PiLp.single_eq_of_ne _ (by exact fun eq => e (congrArg Subtype.val eq))]; simp [e]
  · have ne : i.val≠t := fun e => h (e ▸ i.property)
    simp [h,ne]

theorem coordinate_agrees (S : Sample) (i : ↥S.val) (x : Ep 𝕜 p) :
    coord 𝕜 p i.val x=x.val S i := by
  let A := testEval 𝕜 p (singletonSample i.val) ⟨i.val,by simp [singletonSample]⟩
  let B := testEval 𝕜 p S i
  have inc : treeSpace 𝕜 p ≤ (A-B).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (A-B).isClosed_ker
    apply Submodule.span_le.mpr; rintro _ ⟨t,rfl⟩
    change (col 𝕜 p t (singletonSample i.val)) ⟨i.val,_⟩-(col 𝕜 p t S) i=0
    simp only [col_apply,sub_self]
  exact sub_eq_zero.mp (inc x.property)

theorem sampled_lp (S : Sample) (x : Ep 𝕜 p) :
    ‖WithLp.toLp p (fun t : ↥S.val => coord 𝕜 p t.val x)‖ ≤ ‖x‖ := by
  have eq : WithLp.toLp p (fun t : ↥S.val => coord 𝕜 p t.val x)=x.val S := by
    ext i; exact coordinate_agrees 𝕜 p S i x
  rw [eq]; exact lp.norm_apply_le_norm (by simp) _ _

theorem coord_bound (t : Node) : ‖coord 𝕜 p t‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x; rw [one_mul]
  exact (PiLp.norm_apply_le (x.val (singletonSample t)) ⟨t,by simp [singletonSample]⟩).trans
    (lp.norm_apply_le_norm (by simp) _ _)

theorem coord_basis (s t : Node) : coord 𝕜 p s (basis 𝕜 p t)=if s=t then 1 else 0 :=
  col_apply 𝕜 p t (singletonSample s) ⟨s,by simp [singletonSample]⟩

theorem path_inj (v : ℕ → Bool) : Function.Injective (pathNode v) := by
  intro i j e; have h := congrArg (fun t : Node => t.val.length) e
  simpa [pathNode] using h

theorem take_path (v : ℕ → Bool) (k n : ℕ) (hle : k≤n+1) :
    (pathNode v n).val.take k=List.ofFn (fun i : Fin k => v i) := by
  apply List.ext_getElem
  · simp [pathNode,Nat.min_eq_left hle]
  · intro i h h'; simp only [pathNode,List.getElem_take,List.getElem_ofFn]

private theorem unique_hit (S : Sample) (v : ℕ → Bool) (k j : ℕ)
    (hk : pathNode v k∈S.val) (hj : pathNode v j∈S.val) : k=j := by
  obtain ⟨m,_,len,inj⟩ := S.property
  apply path_inj v; apply inj hk hj
  have a := len _ hk; have b := len _ hj
  simp only [pathNode,List.length_ofFn] at a b
  change (pathNode v k).val.take m=(pathNode v j).val.take m
  rw [take_path _ _ _ a,take_path _ _ _ b]

theorem branch_primal_bound (v : ℕ → Bool) (I : Finset ℕ) (c : ℕ → 𝕜)
    (hc : ∀ n∈I,‖c n‖≤1) : ‖∑ n∈I,c n • basis 𝕜 p (pathNode v n)‖≤1 := by
  change ‖((∑ n∈I,c n • basis 𝕜 p (pathNode v n) : Ep 𝕜 p) : Ambient 𝕜 p)‖≤1
  rw [Submodule.coe_sum]; simp only [SetLike.val_smul,basis]
  apply lp.norm_le_of_forall_le zero_le_one; intro S
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply]
  have form (j : ℕ) : (col 𝕜 p (pathNode v j)) S =
      if h : pathNode v j∈S.val then PiLp.single p ⟨_,h⟩ 1 else 0 := rfl
  by_cases hit : ∃ j∈I,pathNode v j∈S.val
  · obtain ⟨j,hj,mem⟩ := hit
    rw [Finset.sum_eq_single j,form,dif_pos mem,norm_smul,PiLp.norm_single,norm_one,mul_one]
    · exact hc _ hj
    · intro k hk ne; rw [form,dif_neg (fun H => ne (unique_hit S v k j H mem)),smul_zero]
    · simp [hj]
  · rw [sum_eq_zero]; simp
    intro k hk; rw [form,dif_neg (fun H => hit ⟨k,hk,H⟩),smul_zero]

theorem branch_dual_l1 (v : ℕ → Bool) (I : Finset ℕ) (c : ℕ → 𝕜) :
    ‖∑ n∈I,c n • coord 𝕜 p (pathNode v n)‖=∑ n∈I,‖c n‖ := by
  classical
  let phase (n : ℕ) : 𝕜 := (‖c n‖:𝕜)/(c n)
  have z (n : ℕ) : c n*phase n=(‖c n‖:𝕜) := by by_cases h : c n=0 <;> simp [phase,h,mul_div_cancel₀]
  have ph (n : ℕ) : ‖phase n‖≤1 := by by_cases h : c n=0 <;> simp [phase,norm_div,h,norm_ne_zero_iff.mpr]
  let x := ∑ n∈I,phase n • basis 𝕜 p (pathNode v n)
  have xn := branch_primal_bound 𝕜 p v I phase (fun n _ => ph n)
  have ev (j : ℕ) (hj : j∈I) : coord 𝕜 p (pathNode v j) x=phase j := by
    dsimp only [x]; simp only [map_sum,map_smul,coord_basis,smul_eq_mul]
    simp [Function.Injective.eq_iff (path_inj v),mul_ite,hj]
  apply le_antisymm
  · apply (norm_sum_le I (fun n => c n • coord 𝕜 p (pathNode v n))).trans; exact sum_le_sum fun i _ => by apply (ContinuousLinearMap.opNorm_smul_le (c i) (coord 𝕜 p (pathNode v i))).trans; simpa only [mul_one] using mul_le_mul_of_nonneg_left (coord_bound 𝕜 p _) (norm_nonneg (c i))
  · let F := ∑ n∈I,c n • coord 𝕜 p (pathNode v n)
    have val : F x=((∑ n∈I,‖c n‖:ℝ):𝕜) := by
      dsimp only [F]; simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      push_cast; exact sum_congr rfl (fun i hi => by rw [ev i hi,z])
    have h := F.le_opNorm x; rw [val,RCLike.norm_ofReal,abs_of_nonneg (sum_nonneg (fun n _ => norm_nonneg (c n)))] at h
    change ‖x‖≤1 at xn; change _≤‖F‖
    exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left xn (norm_nonneg F))

end Talagrand
