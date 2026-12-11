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
variable (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1≤p)]


def assemble (f : Node →₀ 𝕜) : Ep 𝕜 p := Finsupp.linearCombination 𝕜 (basis 𝕜 p) f

theorem assemble_coord (f : Node →₀ 𝕜) (t : Node) :
    coord 𝕜 p t (assemble 𝕜 p f)=f t := by
  classical
  simp only [assemble,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,coord_basis,smul_eq_mul]
  by_cases h : t∈f.support <;> simp [mul_ite,h,Finsupp.notMem_support_iff.mp]

private def pool (f : Node →₀ 𝕜) (n : ℕ) (v : Fin (n+1) → Bool) : Finset Node := by
  classical
  exact insert (word n v) (f.support.filter (fun t => t.val.take (n+1)=List.ofFn v))

theorem has_best (f : Node →₀ 𝕜) (n : ℕ) (v : Fin (n+1) → Bool) :
    ∃ t : Node,t.val.take (n+1)=List.ofFn v ∧
      ∀ s : Node,s.val.take (n+1)=List.ofFn v → ‖f s‖≤‖f t‖ := by
  classical
  obtain ⟨t,mem,mx⟩ := (pool 𝕜 f n v).exists_max_image (fun s => ‖f s‖) (by simp [pool])
  refine ⟨t,?_,?_⟩
  · rcases mem_insert.mp mem with rfl|h
    · simp [word]
    · exact (mem_filter.mp h).2
  · intro s eq; by_cases hit : s∈f.support
    · exact mx _ (mem_insert_of_mem (mem_filter.mpr ⟨hit,eq⟩))
    · rw [Finsupp.notMem_support_iff.mp hit,norm_zero]; exact norm_nonneg _

def subtreeMaximum (f : Node →₀ 𝕜) (n : ℕ) (v : Fin (n+1) → Bool) : ℝ :=
  ‖f (has_best 𝕜 f n v).choose‖

/-- Exact printed norm on the dense finite-support space. At any given
level the finitely supported input attains every subtree maximum. -/
theorem finite_tree_norm (hp : p≠∞) (f : Node →₀ 𝕜) :
    ‖assemble 𝕜 p f‖=⨆ n : ℕ,(∑ v : Fin (n+1) → Bool,(subtreeMaximum 𝕜 f n v)^p.toReal)^(1/p.toReal) := by
  classical
  let lev (n : ℕ) := (∑ v : Fin (n+1) → Bool,(subtreeMaximum 𝕜 f n v)^p.toReal)^(1/p.toReal)
  have pp := p.toReal_pos_iff_ne_top.mpr hp
  have sub (n : ℕ) : lev n≤‖assemble 𝕜 p f‖ := by
    let w (v : Fin (n+1) → Bool) := (has_best 𝕜 f n v).choose
    have pref (v) : (w v).val.take (n+1)=List.ofFn v := (has_best 𝕜 f n v).choose_spec.1
    have inj : Function.Injective w := by
      intro i j e; apply List.ofFn_injective; rw [←pref,←pref,e]
    let S : Sample := ⟨univ.image w,n+1,by omega,by
      intro t ht; obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      have := congrArg List.length (pref i); simp only [List.length_take,List.length_ofFn] at this; omega,
      by intro t ht u hu eq; obtain ⟨i,_,rfl⟩ := mem_image.mp ht; obtain ⟨j,_,rfl⟩ := mem_image.mp hu
         have e := List.ofFn_injective ((pref i).symm.trans (eq.trans (pref j))); rw [e]⟩
    have m := sampled_lp 𝕜 p S (assemble 𝕜 p f)
    rw [PiLp.norm_eq_sum pp] at m
    simpa only [PiLp.toLp_apply,assemble_coord,Finset.sum_coe_sort S.val (fun t => ‖f t‖^p.toReal),S,Finset.sum_image inj.injOn,lev,subtreeMaximum,w] using m
  letI : Nonempty Sample := ⟨singletonSample (pathNode (fun _ => false) 0)⟩
  change _=⨆ n,lev n
  have bdd : BddAbove (Set.range lev) := ⟨_,by rintro _ ⟨n,rfl⟩; exact sub n⟩
  refine le_antisymm ?_ (ciSup_le sub)
  change ‖(assemble 𝕜 p f).val‖≤_
  rw [lp.norm_eq_ciSup]; apply ciSup_le; intro S
  obtain ⟨n,hn,len,inject⟩ := S.property
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let root (t : ↥S.val) (i : Fin (m+1)) := t.val.val[i.val]'(i.isLt.trans_le (len _ t.property))
  have pref (t : ↥S.val) : t.val.val.take (m+1)=List.ofFn (root t) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left (len _ t.property)]
    · intro i hi hj; simp only [List.getElem_take,List.getElem_ofFn,root]
  have inj : Function.Injective root := by
    intro t u eq; exact Subtype.ext (inject t.property u.property (by change t.val.val.take (m+1)=u.val.val.take (m+1); rw [pref,pref,eq]))
  apply le_trans _ (le_ciSup bdd m)
  rw [PiLp.norm_eq_sum pp]
  apply Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) _ (by positivity : 0≤1/p.toReal)
  calc
    _ ≤ ∑ t : ↥S.val,(subtreeMaximum 𝕜 f m (root t))^p.toReal := by
      apply sum_le_sum; intro t _
      rw [←coordinate_agrees,assemble_coord]
      exact Real.rpow_le_rpow (norm_nonneg _) ((has_best 𝕜 f m (root t)).choose_spec.2 _ (pref t)) pp.le
    _ = ∑ v∈univ.image root,(subtreeMaximum 𝕜 f m v)^p.toReal := by rw [sum_image inj.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _

end Talagrand
