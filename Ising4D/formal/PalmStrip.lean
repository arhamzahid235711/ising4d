import Ising4D.formal.PalmTransport
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A single marked annular increment

The estimates here are deterministic for every pair of finite subsets.
A common point within distance L of a boundary is charged once. Away
from the boundary all errors are counted by ordered pairs whose three
increments lie outside the inner box.
-/

namespace IsingLattice

open Finset IsingCurrent.Palm
open scoped Classical
noncomputable section

theorem commonCount_nonneg (A : Finset Site) (P : PalmPair) : 0 ≤ commonCount A P := by
  rw [commonCount_card]
  exact Nat.cast_nonneg _

theorem commonCount_mono {A B : Finset Site} (h : A ⊆ B) (P : PalmPair) :
    commonCount A P ≤ commonCount B P := by
  unfold commonCount
  refine sum_le_sum_of_subset_of_nonneg h fun _ _ _ => ?_
  split <;> norm_num

theorem commonCount_sdiff {A B : Finset Site} (h : A ⊆ B) (P : PalmPair) :
    commonCount (B \ A) P = commonCount B P - commonCount A P :=
  eq_sub_iff_add_eq.mpr (sum_sdiff h)

theorem commonCount_shift (A : Finset Site) (P : PalmPair) (p : Site) :
    commonCount A ((shiftPair p).symm P) = commonCount (A.map (shift p)) P := by
  rw [commonCount,commonCount,sum_map]
  refine sum_congr rfl fun q _ => ?_
  have he := mem_shift_common p q ((shiftPair p).symm P)
  rw [Equiv.apply_symm_apply] at he
  simp only [shift_apply,he]

/-- Membership in the translated cube uses the same difference
as the third increment of the ordered-pair bound. -/
theorem mem_shift_box (p q : Site) (L : ℕ) :
    q ∈ (box L).map (shift p) ↔ p-q ∈ box L := by
  have hneg (x : Site) : -x ∈ box L ↔ x ∈ box L := by
    simp only [mem_box,Pi.neg_apply]
    exact forall_congr' fun i => by omega
  rw [← hneg,neg_sub]
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    simpa only [shift_apply,add_sub_cancel_right] using hx
  · intro h
    exact mem_map.mpr ⟨q-p,h,sub_add_cancel q p⟩

def radialBand (r U : ℕ) : Finset Site := box U \ box r

theorem radialBand_neg (r U : ℕ) (p : Site) (hp : p ∈ radialBand r U) :
    -p ∈ radialBand r U := by
  have he (L) : -p ∈ box L ↔ p ∈ box L := by
    simp only [mem_box,Pi.neg_apply]
    exact forall_congr' fun i => by omega
  simpa only [radialBand,mem_sdiff,he] using hp

/-- The strip is exactly the set of centres for which the translated
cube fails to lie in the band. -/
def bandStrip (L r U : ℕ) : Finset Site :=
  (radialBand r U).filter fun p => ¬ (box L).map (shift p) ⊆ radialBand r U

def farRow (U L : ℕ) (p : Site) : Finset Site :=
  (box U).filter fun q => p ∉ box L ∧ q ∉ box L ∧ p-q ∉ box L

theorem farPairs_rows (U L : ℕ) (P : PalmPair) :
    commonPairs (farPairs U L) P = ∑ p ∈ box U, if p ∈ commonSites P then
      commonCount (farRow U L p) P else 0 := by
  rw [commonPairs,farPairs,sum_filter,sum_product]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ commonSites P
  · rw [if_pos hp,commonCount,farRow,sum_filter]
    simp [hp]
  · simp [hp]

theorem band_far_rows {U L r : ℕ} (P : PalmPair) :
    (∑ p ∈ radialBand r U, if p ∈ commonSites P then commonCount (farRow U L p) P else 0)
      ≤ commonPairs (farPairs U L) P := by
  rw [farPairs_rows]
  refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ => ?_
  split
  · exact commonCount_nonneg _ _
  · exact le_rfl

/-- After excluding a centred box, both sites of the residual pair
in the same band and their difference lie outside the inner box. -/
theorem band_sdiff_far {L r U : ℕ} (hl : L ≤ r) (p : Site) (hp : p ∈ radialBand r U) :
    radialBand r U \ (box L).map (shift p) ⊆ farRow U L p := by
  intro q hq
  obtain ⟨hq,hd⟩ := mem_sdiff.mp hq
  obtain ⟨hU,hr⟩ := mem_sdiff.mp hq
  exact mem_filter.mpr ⟨hU,fun h => (mem_sdiff.mp hp).2 (box_mono hl h),
    fun h => hr (box_mono hl h),mt (mem_shift_box p q L).mpr hd⟩

/-- For a good centre, every site of the preceding band is far. -/
theorem adjacent_far {L r U : ℕ} (hl : L ≤ r) (hr : r ≤ U) (p : Site)
    (hp : p ∈ radialBand r U) (hb : (box L).map (shift p) ⊆ radialBand r U) :
    radialBand L r ⊆ farRow U L p := by
  intro q hq
  obtain ⟨hqr,hql⟩ := mem_sdiff.mp hq
  exact mem_filter.mpr ⟨box_mono hr hqr,fun h => (mem_sdiff.mp hp).2 (box_mono hl h),
    hql,fun h => (mem_sdiff.mp (hb ((mem_shift_box p q L).mpr h))).2 hqr⟩

/-- Sum a bounded cost over common marks. A sharper estimate is
needed only at centres whose whole translated cube lies in the band. -/
theorem strip_budget (L r U : ℕ) (P : PalmPair) (Y : Site → ℝ)
    {c d : ℝ} (hd : 0 ≤ d)
    (hbad : ∀ p ∈ radialBand r U, Y p ≤ c)
    (hgood : ∀ p ∈ radialBand r U, (box L).map (shift p) ⊆ radialBand r U →
      Y p ≤ d * commonCount (farRow U L p) P) :
    (∑ p ∈ radialBand r U, if p ∈ commonSites P then Y p else 0) ≤
      c * commonCount (bandStrip L r U) P + d * commonPairs (farPairs U L) P := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (band_far_rows (U := U) (L := L) (r := r) P) hd))
  rw [commonCount,bandStrip,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases hi : p ∈ commonSites P
  · by_cases he : (box L).map (shift p) ⊆ radialBand r U
    · simpa [hi,he] using hgood p hp he
    · simpa [hi,he] using (hbad p hp).trans (le_add_of_nonneg_right
        (mul_nonneg hd (commonCount_nonneg (farRow U L p) P)))
  · simp [hi]

/-- Laplace test at a nonnegative parameter, including zero. -/
def palmExp (s x : ℝ) : ℝ := Real.exp (-(s*x))

theorem palmExp_bounds {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    0 ≤ palmExp s x ∧ palmExp s x ≤ 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hx))⟩

theorem one_sub_palmExp {s x : ℝ} : 1 - palmExp s x ≤ s*x := by
  unfold palmExp
  linarith only [Real.add_one_le_exp (-(s*x))]

theorem palmExp_diff {s x y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) (hyx : y ≤ x) :
    |palmExp s x - palmExp s y| ≤ s*(x-y) := by
  have he : palmExp s x ≤ palmExp s y :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hyx hs))
  have hf : palmExp s x = palmExp s y * palmExp s (x-y) := by
    unfold palmExp
    rw [← Real.exp_add]
    congr 1
    ring
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he),hf]
  have ht := (palmExp_bounds hs (sub_nonneg.mpr hyx)).2
  simpa only [mul_one,mul_sub] using
    le_trans (mul_le_of_le_one_left (sub_nonneg.mpr ht) (palmExp_bounds hs hy).2)
      (one_sub_palmExp (s := s) (x := x-y))

/-- The marked Laplace test viewed from each common point. -/
def centeredSum (L r U : ℕ) (s : ℝ) (P : PalmPair) : ℝ :=
  ∑ p ∈ radialBand r U, if p ∈ commonSites P then
    palmExp s (commonCount (box L) ((shiftPair p).symm P)) else 0

theorem marked_strip_bound {L r U : ℕ} (hl : L ≤ r) {s : ℝ} (hs : 0 ≤ s) (P : PalmPair) :
    let Z := commonCount (radialBand r U) P
    |Z * palmExp s Z - centeredSum L r U s P| ≤
      commonCount (bandStrip L r U) P + s * commonPairs (farPairs U L) P := by
  let Z := commonCount (radialBand r U) P
  let X := fun p => commonCount ((box L).map (shift p)) P
  let Y := fun p => |palmExp s Z - palmExp s (X p)|
  have hbad (p : Site) (_ : p ∈ radialBand r U) : Y p ≤ 1 := by
    obtain ⟨hz,hz'⟩ := palmExp_bounds hs (show 0 ≤ Z from commonCount_nonneg _ _)
    obtain ⟨hx,hx'⟩ := palmExp_bounds hs (show 0 ≤ X p from commonCount_nonneg _ _)
    exact abs_le.mpr ⟨by linarith only [hz,hx'],by linarith only [hx,hz']⟩
  have hgood (p : Site) (hp : p ∈ radialBand r U)
      (hg : (box L).map (shift p) ⊆ radialBand r U) :
      Y p ≤ s * commonCount (farRow U L p) P := by
    refine le_trans (palmExp_diff hs (commonCount_nonneg _ _) (commonCount_mono hg P)) ?_
    rw [← commonCount_sdiff hg]
    exact mul_le_mul_of_nonneg_left (commonCount_mono (band_sdiff_far hl p hp) P) hs
  have ht := strip_budget L r U P Y hs hbad hgood
  rw [one_mul] at ht
  refine le_trans ?_ ht
  change |(∑ p ∈ radialBand r U, if p ∈ commonSites P then (1 : ℝ) else 0) * palmExp s Z -
    centeredSum L r U s P| ≤ _
  rw [sum_mul,centeredSum,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun p _ => ?_)
  by_cases hp : p ∈ commonSites P <;> simp [hp,commonCount_shift,Y,X]

/-- The adjacent increment is accompanied by another increment on
the new band. Their product supplies a quadratic error in s. -/
theorem adjacent_strip_bound {L r U : ℕ} (hl : L ≤ r) (hr : r ≤ U)
    {s : ℝ} (hs : 0 ≤ s) (P : PalmPair) :
    let Z := commonCount (radialBand r U) P
    let X := fun n => commonCount (box n) P
    |palmExp s (X r) * (1 - palmExp s Z) - palmExp s (X L) * (1 - palmExp s Z)| ≤
      s * commonCount (bandStrip L r U) P + s^2 * commonPairs (farPairs U L) P := by
  let Z := commonCount (radialBand r U) P
  let X := fun n => commonCount (box n) P
  let δ := |palmExp s (X r) - palmExp s (X L)|
  have hδ : 0 ≤ δ := abs_nonneg _
  have hδ' : δ ≤ 1 := by
    obtain ⟨ha,hb⟩ := palmExp_bounds hs (show 0 ≤ X r from commonCount_nonneg _ _)
    obtain ⟨hc,hd⟩ := palmExp_bounds hs (show 0 ≤ X L from commonCount_nonneg _ _)
    exact abs_le.mpr ⟨by linarith only [ha,hd],by linarith only [hb,hc]⟩
  have hgood (p : Site) (hp : p ∈ radialBand r U)
      (hg : (box L).map (shift p) ⊆ radialBand r U) :
      s*δ ≤ s^2 * commonCount (farRow U L p) P := by
    rw [pow_two,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hs
    refine le_trans (palmExp_diff hs (commonCount_nonneg _ _) (commonCount_mono (box_mono hl) P)) ?_
    rw [← commonCount_sdiff (box_mono hl)]
    exact mul_le_mul_of_nonneg_left (commonCount_mono (adjacent_far hl hr p hp hg) P) hs
  have ht := strip_budget L r U P (fun _ => s*δ) (sq_nonneg s)
    (fun _ _ => mul_le_of_le_one_right hs hδ') hgood
  dsimp only
  rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr
    (palmExp_bounds hs (commonCount_nonneg _ _)).2)]
  refine le_trans (mul_le_mul_of_nonneg_left one_sub_palmExp hδ) (le_trans (le_of_eq ?_) ht)
  change δ * (s * Z) = _
  rw [show δ * (s * Z) = s*δ*Z by ring]
  unfold Z commonCount
  simp only [mul_sum,mul_ite,mul_one,mul_zero]

private theorem sum_mem_box {p q : Site} {r L : ℕ} (hp : p ∈ box r) (hq : q ∈ box L) :
    p+q ∈ box (r+L) := by
  refine mem_box.mpr fun i => ?_
  have := mem_box.mp hp i
  have := mem_box.mp hq i
  rw [Pi.add_apply]
  omega

/-- The exact strip sits inside two radial strips of width L. -/
theorem bandStrip_cover {L r U : ℕ} (hu : L ≤ U) :
    bandStrip L r U ⊆ radialBand r (r+L) ∪ radialBand (U-L) U := by
  intro p hp
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  obtain ⟨hu',hr⟩ := mem_sdiff.mp hp
  by_cases h : p ∈ box (r+L)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hr⟩)
  refine mem_union_right _ (mem_sdiff.mpr ⟨hu',fun hx => hb ?_⟩)
  intro q hq
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · obtain ⟨x,hx',rfl⟩ := mem_map.mp hq
    rw [shift_apply,add_comm]
    simpa only [Nat.sub_add_cancel hu] using sum_mem_box hx hx'
  · intro hq'
    have hs := sum_mem_box hq' ((mem_shift_box p q L).mp hq)
    exact h (by simpa only [add_sub_cancel] using hs)

end
end IsingLattice
