/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Models
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

open Metric MeasureTheory.Measure TopologicalSpace
abbrev intervalMeasure := (volume : Measure ℝ).restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure intervalMeasure := ⟨by simp [intervalMeasure]⟩

private theorem toCircle : MeasurePreserving ((↑) : ℝ → UnitAddCircle) intervalMeasure volume := by
  have eq : intervalMeasure = volume.restrict (Set.Ioc 0 (0+1:ℝ)) := by
    unfold intervalMeasure; rw [zero_add]; exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [eq]; exact UnitAddCircle.measurePreserving_mk 0

/-- Membership in a countable family of metric balls separates circle points
uniformly after a finite prefix, by compactness. -/
def code (w : UnitAddCircle) (i : ℕ) : Bool :=
  decide (dist w (denseSeq UnitAddCircle i.unpair.1) < 1/((i.unpair.2:ℝ)+1))

theorem code_measurable (i : ℕ) : Measurable (fun w => code w i) := by
  classical
  have eq : (fun w => code w i) = (fun w => if w∈ball (denseSeq UnitAddCircle i.unpair.1) (1/((i.unpair.2:ℝ)+1)) then true else false) := by
    funext w; dsimp [code,mem_ball]; split_ifs <;> simp_all
  rw [eq]; exact measurable_const.ite isOpen_ball.measurableSet measurable_const

theorem code_mesh {δ : ℝ} (dp : 0<δ) :
    ∃ m : ℕ,∀ u v : UnitAddCircle,(∀ i<m,code u i=code v i) → dist u v≤δ := by
  classical
  obtain ⟨j,hj⟩ := exists_nat_gt (2/δ)
  let r := 1/((j:ℝ)+1)
  have rp : 0<r := by dsimp [r]; positivity
  have small : 2*r≤δ := by
    dsimp [r]; rw [mul_one_div,div_le_iff₀ (by positivity)]
    nlinarith only [(div_lt_iff₀ dp).mp hj,dp]
  let center := denseSeq UnitAddCircle
  obtain ⟨F,cover⟩ := isCompact_univ.elim_finite_subcover (fun n => ball (center n) r)
    (fun n => isOpen_ball) (by
      intro u _; obtain ⟨n,h⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq UnitAddCircle) u r rp
      exact mem_iUnion.mpr ⟨n,by simpa [mem_ball,center,dist_comm] using h⟩)
  refine ⟨F.sup (fun n => Nat.pair n j)+1,?_⟩
  intro u v same
  obtain ⟨n,hn,mem⟩ := mem_iUnion₂.mp (cover (mem_univ u))
  have i := same (Nat.pair n j) (Nat.lt_succ_of_le (Finset.le_sup (f := fun n => Nat.pair n j) hn))
  have left : code u (Nat.pair n j)=true := by simpa [code,Nat.unpair_pair,r,center,mem_ball] using mem
  rw [left] at i
  have right : dist v (center n)<r := by simpa [code,Nat.unpair_pair,r,center] using i.symm
  have d := dist_triangle u (center n) v
  change dist u (center n)<r at mem
  linarith [dist_comm v (center n)]

def rowBits (j : ℕ) (x : ℝ) : ℕ → Bool := code ((2*(j:ℤ)) • (x:UnitAddCircle))

theorem row_measurable (j i : ℕ) : Measurable (fun x => rowBits j x i) := by
  apply (code_measurable i).comp
  exact ((continuous_const_smul (2*(j:ℤ))).comp (AddCircle.continuous_mk' (1:ℝ))).measurable

theorem rare_pair (i j : ℕ) (ne : i≠j) (δ : ℝ) :
    intervalMeasure {x : ℝ | dist ((2*(i:ℤ)) • (x:UnitAddCircle)) ((2*(j:ℤ)) • (x:UnitAddCircle)) ≤δ} ≤
      ENNReal.ofReal (2*δ) := by
  have n : (i:ℤ)-(j:ℤ)≠0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  have big : 1 < |2*(i:ℤ)-2*(j:ℤ)| := by rw [lt_abs]; omega
  have mp : MeasurePreserving (fun x : ℝ => (2*(i:ℤ)-2*(j:ℤ)) • (x:UnitAddCircle)) intervalMeasure volume :=
    (AddCircle.ergodic_zsmul (T := 1) big).toMeasurePreserving.comp toCircle
  have eq : {x : ℝ | dist ((2*(i:ℤ)) • (x:UnitAddCircle)) ((2*(j:ℤ)) • (x:UnitAddCircle)) ≤δ} =
      (fun x : ℝ => (2*(i:ℤ)-2*(j:ℤ)) • (x:UnitAddCircle)) ⁻¹' closedBall 0 δ := by
    ext x; simp [mem_closedBall,dist_eq_norm,sub_smul]
  rw [eq,mp.measure_preimage measurableSet_closedBall.nullMeasurableSet,AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

end Talagrand
