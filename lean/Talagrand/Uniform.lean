/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Talagrand.Bisection
public import Talagrand.Circle
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Talagrand
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal Pointwise BigOperators

open MeasureTheory.Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private structure Partition (μ : Measure Ω) (n : ℕ) where
  idx : Ω → ℕ
  meas : Measurable idx
  lt : ∀ x,idx x<2^n
  mass : ∀ j<2^n,μ.real {x | idx x=j} = 1/(2:ℝ)^n

private def base (μ : Measure Ω) [IsProbabilityMeasure μ] : Partition μ 0 :=
  ⟨fun _ => 0,measurable_const,by simp,by
    intro j hj; have : j=0 := by simp at hj; omega
    simp [this]⟩

private theorem refine_partition (sp : splittable μ) {n : ℕ} (P : Partition μ n) :
    ∃ Q : Partition μ (n+1), ∀ x,2*P.idx x≤Q.idx x ∧ Q.idx x≤2*P.idx x+1 := by
  classical
  let cell (j : ℕ) := {x | P.idx x=j}
  have cm (j) : MeasurableSet (cell j) := measurableSet_eq_fun P.meas measurable_const
  have cut (j : ℕ) := exact_submeasure μ sp (cell j) (cm j) (μ.real (cell j)/2) (by positivity)
    (by linarith only [measureReal_nonneg (μ := μ) (s := cell j)])
  choose L sub lm mass using cut
  let E := ⋃ j,L j
  have em : MeasurableSet E := MeasurableSet.iUnion lm
  let q (x : Ω) := 2*P.idx x+if x∈E then 0 else 1
  have qm : Measurable q := (measurable_const.mul P.meas).add (measurable_const.ite em measurable_const)
  have half (j : ℕ) (x : Ω) (h : P.idx x=j) : x∈E ↔ x∈L j := by
    constructor
    · intro hx; obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have eq : P.idx x=i := sub i hi; simpa [←eq,h] using hi
    · exact fun hx => mem_iUnion.mpr ⟨j,hx⟩
  have left (j : ℕ) : {x | q x=2*j}=L j := by
    ext x; change q x=_ ↔ _; by_cases h : x∈E
    · simp only [q,if_pos h,add_zero]; constructor
      · intro e; exact (half j x (by omega)).mp h
      · intro e; rw [show P.idx x=j from sub j e]
    · simp only [q,if_neg h]; constructor
      · omega
      · intro e; exact (h (mem_iUnion.mpr ⟨j,e⟩)).elim
  have right (j : ℕ) : {x | q x=2*j+1}=cell j \ L j := by
    ext x; change q x=_ ↔ P.idx x=j ∧ x∉L j
    by_cases h : x∈E
    · simp only [q,if_pos h,add_zero]; constructor
      · omega
      · rintro ⟨eq,ne⟩; exact (ne ((half j x eq).mp h)).elim
    · simp only [q,if_neg h]; constructor
      · intro eq; exact ⟨by omega,fun e => h (mem_iUnion.mpr ⟨j,e⟩)⟩
      · rintro ⟨eq,_⟩; rw [eq]
  have grow (x : Ω) : 2*P.idx x≤q x ∧ q x≤2*P.idx x+1 := by dsimp [q]; split_ifs <;> omega
  refine ⟨⟨q,qm,fun x => by rw [pow_succ]; have := P.lt x; have := grow x; omega,?_⟩,grow⟩
  intro i hi; rw [pow_succ] at hi ⊢
  have j : i/2<2^n := by omega
  have m := P.mass (i/2) j; change μ.real (cell (i/2))=_ at m
  rcases Nat.mod_two_eq_zero_or_one i with e|e
  · rw [show i=2*(i/2) by omega,left,mass,m]; ring
  · rw [show i=2*(i/2)+1 by omega,right,measureReal_sdiff (sub _) (lm _),mass,m]; ring

/-- A finite atomless probability space has a measurable uniform variable,
without a countable-generation assumption on its sigma-algebra. -/
theorem uniform_coordinate (sp : splittable μ) : ∃ f : Ω → ℝ,MeasurePreserving f μ intervalMeasure := by
  classical
  let P : (n : ℕ) → Partition μ n := Nat.rec (base μ) (fun _ Q => (refine_partition sp Q).choose)
  have step (n : ℕ) (x : Ω) : 2*(P n).idx x≤(P (n+1)).idx x ∧ (P (n+1)).idx x≤2*(P n).idx x+1 :=
    (refine_partition sp (P n)).choose_spec x
  let f (n : ℕ) (x : Ω) := ((P n).idx x:ℝ)/(2:ℝ)^n
  let u (n : ℕ) (x : Ω) := (((P n).idx x:ℝ)+1)/(2:ℝ)^n
  let X (x : Ω) := ⨆ n,f n x
  have xm : Measurable X := Measurable.iSup fun n => ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (P n).meas).div_const _
  have lo (n : ℕ) (x : Ω) : f n x≤u n x := by dsimp [f,u]; gcongr; linarith
  have hi (n : ℕ) (x : Ω) : u n x≤1 := by
    dsimp [u]; rw [div_le_one (by positivity)]; exact_mod_cast (P n).lt x
  have lower (n : ℕ) (x : Ω) : f n x≤X x :=
    le_ciSup (show BddAbove (Set.range fun n => f n x) from ⟨1,by rintro _ ⟨n,rfl⟩; exact (lo n x).trans (hi n x)⟩) n
  have upper (n : ℕ) (x : Ω) : X x≤u n x := by
    have mon : Monotone (fun n => f n x) := monotone_nat_of_le_succ fun k => by
      dsimp [f]; rw [pow_succ]; field_simp; rw [mul_comm]; exact_mod_cast (step k x).1
    have anti : Antitone (fun n => u n x) := antitone_nat_of_succ_le fun k => by
      dsimp [u]; rw [pow_succ]; field_simp; have h : ((P (k+1)).idx x:ℝ) ≤ 2*((P k).idx x:ℝ)+1 := by exact_mod_cast (step k x).2
      linarith
    apply ciSup_le; intro i
    rcases le_total i n with e|e
    · exact (mon e).trans (lo n x)
    · exact (lo i x).trans (anti e)
  have counts (n k : ℕ) (hk : k≤2^n) : μ.real {x | (P n).idx x<k}=k/(2:ℝ)^n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have eq : {x | (P n).idx x<k+1}={x | (P n).idx x<k} ∪ {x | (P n).idx x=k} := by ext x; simp; omega
      rw [eq,measureReal_union (μ := μ) (s₁ := {x | (P n).idx x<k}) (s₂ := {x | (P n).idx x=k}) (Set.disjoint_left.mpr (fun x (hlt : (P n).idx x<k) (e : (P n).idx x=k) => by omega))
        (measurableSet_eq_fun (P n).meas measurable_const),ih (by omega),(P n).mass k (by omega)]
      push_cast; ring
  have cdf (t : ℝ) (ht : 0≤t) (ht' : t≤1) : μ.real {x | X x≤t}=t := by
    have err (n : ℕ) : |μ.real {x | X x≤t}-t|≤1/(2:ℝ)^n := by
      let K := ⌊t*(2:ℝ)^n⌋₊
      have powpos : (0:ℝ)<2^n := by positivity
      have kl : (K:ℝ)≤t*2^n := Nat.floor_le (by positivity)
      have ku : t*2^n<(K:ℝ)+1 := Nat.lt_floor_add_one _
      have knR : (K:ℝ)≤(2:ℝ)^n := kl.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht' powpos.le)
      have kn : K≤2^n := by exact_mod_cast knR
      have left : {x | (P n).idx x<K}⊆{x | X x≤t} := by
        intro x hx; apply (upper n x).trans; apply (div_le_iff₀ powpos).mpr
        have e : ((P n).idx x:ℝ)+1≤K := by exact_mod_cast (show (P n).idx x<K from hx)
        exact e.trans kl
      have right : {x | X x≤t}⊆{x | (P n).idx x<min (K+1) (2^n)} := by
        intro x hx; apply lt_min _ ((P n).lt x)
        have v := (lower n x).trans hx; change ((P n).idx x:ℝ)/2^n≤t at v
        have e := ((div_le_iff₀ powpos).mp v).trans_lt ku
        exact_mod_cast e
      have l := measureReal_mono (μ := μ) left; have r := measureReal_mono (μ := μ) right
      rw [counts n K kn] at l; rw [counts n _ (min_le_right ..)] at r
      have mn : ((min (K+1) (2^n):ℕ):ℝ)≤(K:ℝ)+1 := by exact_mod_cast min_le_left (K+1) (2^n)
      apply abs_le.mpr; constructor <;> field_simp at l r ⊢ <;> linarith
    have lim : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' lim err))
  refine ⟨X,xm,?_⟩
  apply Measure.ext_of_Iic; intro t; rw [Measure.map_apply xm measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  have inter : Set.Iic t ∩ Set.Icc (0:ℝ) 1=Set.Icc 0 (min t 1) := by ext; simp; tauto
  rw [inter,Real.volume_Icc,sub_zero]
  rcases lt_or_ge t 0 with neg|pos
  · have empty : X ⁻¹' Set.Iic t=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => by
      have l := lower 0 x; change X x≤t at hx
      have nn : 0≤f 0 x := by dsimp [f]; positivity
      linarith)
    simp [empty,ENNReal.ofReal_of_nonpos (show min t 1≤0 from (min_le_left ..).trans neg.le)]
  · have eq : X ⁻¹' Set.Iic t={x | X x≤min t 1} := by
      ext x; exact ⟨fun h => le_min h ((upper 0 x).trans (hi 0 x)),fun h => h.trans (min_le_left ..)⟩
    rw [eq,←ofReal_measureReal (μ := μ) (s := {x | X x≤min t 1}),cdf _ (le_min pos zero_le_one) (min_le_right ..)]

end Talagrand
