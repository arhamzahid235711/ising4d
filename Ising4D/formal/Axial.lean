import Ising4D.formal.Hardy
import Mathlib.Data.Nat.Log

/-!
# From the reflected axial spin inequality to the quantitative Hardy lemma

The standing lower input is equation (dp), with an explicit cutoff B on n.
The conclusion uses the four-dimensional box bubble and an explicit
constant independent of the upper cutoff. An independent positive bound
on the finitely many initial axial distances is exposed as an assumption.
-/

open Finset

namespace IsingLattice
noncomputable section

@[simp] theorem axis_zero : axis 0 = 0 := by
  funext i
  simp [axis]

@[simp] theorem l1_axis (r : ℕ) : l1 (axis r) = r := by
  simp [l1, axis, apply_ite Int.natAbs]

theorem axis_nonneg {G : Site → ℝ} (h : AxialLower G) (r : ℕ) :
    0 ≤ G (axis r) := (h (axis r) r (by simp)).1

theorem axis_antitone {G : Site → ℝ} (h : AxialLower G) :
    Antitone (fun r => G (axis r)) :=
  fun r s hrs => (h (axis r) s (by simpa using hrs)).2

theorem axis_le_one {G : Site → ℝ} (h : AxialLower G) (h0 : G 0 = 1) (r : ℕ) :
    G (axis r) ≤ 1 := by
  simpa [h0] using axis_antitone h (Nat.zero_le r)

theorem scale_succ (i : ℕ) : scale (i+1) = scale i + scale i := by
  simp [scale, pow_succ]
  ring

theorem scale_pos (i : ℕ) : 0 < scale i := by
  unfold scale
  positivity

theorem scale_monotone : Monotone scale :=
  monotone_nat_of_le_succ fun i => by rw [scale_succ]; omega

theorem axial_step {G : Site → ℝ} (h : AxialLower G) (i : ℕ) :
    axial G (i+1) ≤ 4 * axial G i := by
  have hm := axis_antitone h (scale_monotone (Nat.le_succ i))
  unfold axial
  apply (mul_le_mul_of_nonneg_left hm (sq_nonneg (scale (i+1) : ℝ))).trans
  rw [scale_succ, Nat.cast_add]
  exact le_of_eq (by ring)

/-- Includes the additive one. The term k = 0 in the sum is zero. -/
def axialPrefix (G : Site → ℝ) (r : ℕ) : ℝ :=
  1 + ∑ k ∈ range r, (k : ℝ) * G (axis k)

theorem axialPrefix_mono {G : Site → ℝ} (h : AxialLower G) :
    Monotone (axialPrefix G) := by
  intro r s hrs
  exact add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (range_mono hrs)
      (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (axis_nonneg h k)))

theorem axialPrefix_eight {G : Site → ℝ} (h : AxialLower G) (h0 : G 0 = 1) :
    axialPrefix G 8 ≤ 65 := by
  calc
    _ ≤ 1 + ∑ _ ∈ range 8, (8 : ℝ) * 1 := by
      apply add_le_add le_rfl
      refine sum_le_sum fun i hi => ?_
      have hi' : (i : ℝ) ≤ 8 := by exact_mod_cast (mem_range.mp hi).le
      exact mul_le_mul hi' (axis_le_one h h0 i) (axis_nonneg h i) (by norm_num)
    _ = _ := by norm_num

theorem axialPrefix_step {G : Site → ℝ} (h : AxialLower G) (i : ℕ) :
    axialPrefix G (scale (i+1)) ≤ axialPrefix G (scale i) + 2 * axial G i := by
  rw [scale_succ, axialPrefix, sum_range_add, ← add_assoc]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _ ∈ range (scale i), (2 * (scale i : ℝ)) * G (axis (scale i)) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := Nat.cast_le (α := ℝ) |>.mpr (mem_range.mp hj).le
      rw [Nat.cast_add]
      exact mul_le_mul (by linarith) (axis_antitone h (Nat.le_add_right _ _))
        (axis_nonneg h _) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, axial]; ring

theorem axialPrefix_dyadic {G : Site → ℝ} (h : AxialLower G) (h0 : G 0 = 1) (i : ℕ) :
    axialPrefix G (scale (i+1)) ≤ 65 + 2 * partialSum (axial G) i := by
  induction i with
  | zero =>
    have h8 : axialPrefix G (scale 0) ≤ 65 := axialPrefix_eight h h0
    have ht : partialSum (axial G) 0 = axial G 0 := by simp [partialSum]
    rw [ht]
    exact (axialPrefix_step h 0).trans (add_le_add h8 le_rfl)
  | succ i ih =>
    rw [partialSum_next]
    linarith [axialPrefix_step h (i+1)]

theorem axialPrefix_four {G : Site → ℝ} (h : AxialLower G) (h0 : G 0 = 1) (i : ℕ) :
    axialPrefix G (4 * scale i + 1) ≤ 65 + 42 * partialSum (axial G) i := by
  have hr : 4 * scale i + 1 ≤ scale (i+2+1) := by
    rw [scale_succ, scale_succ (i+1), scale_succ i]
    have := scale_pos i
    omega
  apply (axialPrefix_mono h hr).trans
  apply (axialPrefix_dyadic h h0 (i+2)).trans
  have hs : axial G i ≤ partialSum (axial G) i :=
    single_le_sum (fun j _ => axial_nonneg G h j) (mem_range.mpr (Nat.lt_succ_self i))
  rw [partialSum_next, partialSum_next]
  linarith [axial_step h i, axial_step h (i+1)]

/-- The restricted form of the spin input, equation (dp), for
n₀ ≤ n ≤ B. In the paper 4B ≤ L* is sufficient. -/
def AxialInput (G : Site → ℝ) (n₀ B : ℕ) (b : ℝ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → n ≤ B →
    b ≤ ((n : ℝ)^2 * G (axis n)) * axialPrefix G (4*n+1)

def hardyConstant (b δ : ℝ) : ℝ := min (δ^2) (b / (65/δ + 42))

theorem hardyConstant_pos {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    0 < hardyConstant b δ := by
  unfold hardyConstant
  positivity

theorem axial_product {G : Site → ℝ} (h : AxialLower G) (h0 : G 0 = 1)
    {n₀ B : ℕ} {b δ : ℝ} (hδ : 0 < δ)
    (hinit : ∀ k ≤ max 8 n₀, δ ≤ G (axis k))
    (hdp : AxialInput G n₀ B b) (i : ℕ) (hi : scale i ≤ B) :
    hardyConstant b δ ≤ axial G i * partialSum (axial G) i := by
  have small (j : ℕ) (hj : scale j ≤ max 8 n₀) : δ ≤ axial G j := by
    have hl : 1 ≤ (scale j : ℝ) := by exact_mod_cast scale_pos j
    exact (hinit _ hj).trans (le_mul_of_one_le_left (axis_nonneg h _)
      (one_le_pow₀ hl))
  have hs : δ ≤ partialSum (axial G) i :=
    (small 0 (show 8 ≤ max 8 n₀ from le_max_left _ _)).trans
      (single_le_sum (fun j _ => axial_nonneg G h j) (mem_range.mpr (by omega)))
  by_cases hsml : scale i ≤ max 8 n₀
  · exact (min_le_left _ _).trans (by
      rw [sq]
      exact mul_le_mul (small i hsml) hs hδ.le (axial_nonneg G h _))
  have hd : 0 < 65/δ + 42 := by positivity
  refine (min_le_right _ _).trans ((div_le_iff₀ hd).mpr ?_)
  have hu : axialPrefix G (4 * scale i + 1) ≤
      partialSum (axial G) i * (65/δ + 42) := by
    have he := mul_le_mul_of_nonneg_right hs (show 0 ≤ 65/δ by positivity)
    rw [mul_div_cancel₀ _ hδ.ne'] at he
    linarith [axialPrefix_four h h0 i]
  apply (hdp _ (by omega) hi).trans
  rw [mul_assoc (axial G i)]
  exact mul_le_mul_of_nonneg_left hu (axial_nonneg G h i)

/-- The full interval lemma under the stated pointwise spin inputs. -/
theorem annular_from_dp {G : Site → ℝ} (h : AxialLower G) (h0 : G 0 = 1)
    {n₀ B : ℕ} {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hinit : ∀ k ≤ max 8 n₀, δ ≤ G (axis k))
    (hdp : AxialInput G n₀ B b) (m k : ℕ) (hn : scale (m+k) ≤ B) :
    let c := hardyConstant b δ
    c * Real.log (1 + c * k / partialSum (axial G) m ^ 2) ≤
      4 * 8^4 * (bubble G (2 * 2^(m+k)) - bubble G (2 * 2^m)) := by
  apply annular_bubble G h (hardyConstant_pos hb hδ)
  exact fun i hi => axial_product h h0 hδ hinit hdp i ((scale_monotone hi).trans hn)

end
end IsingLattice
