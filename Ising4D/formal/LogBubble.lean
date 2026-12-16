import Ising4D.formal.Axial

/-!
# The log-log bound, uniformly on all integer radii up to the spin cutoff

This is the concluding summation in Lemma hardy. As in Axial, the standing
spin inputs are explicit. Neither a temperature asymptotic nor a comparison
with the visit bubble is used.
-/

open Real
namespace IsingLattice
noncomputable section

theorem lower_scale {R : ℕ} (h : 8 ≤ R) : scale (Nat.log 2 (R/8)) ≤ R := by
  have hp := Nat.pow_log_le_self 2 (show R/8 ≠ 0 by omega)
  unfold scale
  omega

theorem upper_scale (R : ℕ) : R < 16 * 2 ^ Nat.log 2 (R/8) := by
  have hp := Nat.lt_pow_succ_log_self (show 1 < 2 by omega) (R/8)
  rw [pow_succ] at hp
  omega

theorem log_radius {R : ℕ} (hR : 0 < R) : log R ≤ 16 + Nat.log 2 (R/8) := by
  let n := Nat.log 2 (R/8)
  have h : (R : ℝ) ≤ 16 * 2^n := by exact_mod_cast (upper_scale R).le
  apply (log_le_log (Nat.cast_pos.mpr hR) h).trans
  rw [log_mul (by norm_num) (by positivity), log_pow]
  have h2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hn : (n : ℝ) * log 2 ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
  exact add_le_add (log_le_self (by norm_num)) hn

theorem log_radius_compare {R : ℕ} (hR : 3 ≤ R) {c A : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hA' : A ≤ 64) :
    log (log R) ≤ log (16 + 4096/c) + log (1 + c * Nat.log 2 (R/8) / A^2) := by
  let n := Nat.log 2 (R/8)
  have hlog : 0 < log R := log_pos (by exact_mod_cast (show 1 < R by omega))
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log hlog
  apply (log_radius (show 0 < R by omega)).trans
  have hsq : A^2 ≤ 4096 := by
    apply (pow_le_pow_left₀ hA.le hA' 2).trans
    norm_num
  have hnn : 0 ≤ c * (n : ℝ) := by positivity
  have ha : c * (n : ℝ) / 4096 ≤ c * n / A^2 :=
    div_le_div_of_nonneg_left hnn (by positivity) hsq
  have hb := mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ 4096/c by positivity)
  rw [show 4096/c * (c * (n:ℝ) / 4096) = n by field_simp; ring] at hb
  change 16 + (n:ℝ) ≤ (16 + 4096/c) * (1 + c * (n:ℝ) / A^2)
  have : 0 ≤ c * (n:ℝ) / A^2 := by positivity
  linarith [show (0:ℝ) < 4096/c by positivity]

def logBubbleConstant (c : ℝ) := log (16 + 4096/c) + 4 * 8^4 / c

theorem logBubbleConstant_pos {c : ℝ} (hc : 0 < c) : 0 < logBubbleConstant c := by
  have h : 1 < 16 + 4096/c := by linarith [show (0:ℝ) < 4096/c by positivity]
  exact add_pos (log_pos h) (by positivity)

/-- The constant depends only on the uniform spin inputs b and δ, independent
of the cutoff B and the integer radius R. -/
theorem loglog_bubble {G : Site → ℝ} (h : AxialLower G) (h0 : G 0 = 1)
    {n₀ B : ℕ} {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hinit : ∀ k ≤ max 8 n₀, δ ≤ G (axis k))
    (hdp : AxialInput G n₀ B b) {R : ℕ} (h3 : 3 ≤ R) (hR : R ≤ B) :
    log (log R) ≤ logBubbleConstant (hardyConstant b δ) * bubble G R := by
  let c := hardyConstant b δ
  have hc : 0 < c := hardyConstant_pos hb hδ
  have hK : 1 < 16 + 4096/c := by linarith [show (0:ℝ) < 4096/c by positivity]
  have hlog : log (16 + 4096/c) ≤ log (16 + 4096/c) * bubble G R :=
    le_mul_of_one_le_right (log_pos hK).le (bubble_one G h0 R)
  have h1 : 0 < bubble G R := lt_of_lt_of_le zero_lt_one (bubble_one G h0 R)
  change log (log R) ≤ (log (16 + 4096/c) + 4 * 8^4 / c) * bubble G R
  rw [add_mul]
  by_cases h8 : 8 ≤ R
  · let n := Nat.log 2 (R/8)
    have hn : scale n ≤ R := lower_scale h8
    have ha : partialSum (axial G) 0 = 64 * G (axis 8) := by
      norm_num [partialSum, axial, scale]
    have hA : 0 < partialSum (axial G) 0 := by
      rw [ha]
      exact mul_pos (by norm_num) (lt_of_lt_of_le hδ (hinit 8 (le_max_left _ _)))
    have hA' : partialSum (axial G) 0 ≤ 64 := by
      rw [ha]
      linarith [axis_le_one h h0 8]
    apply (log_radius_compare h3 hc hA hA').trans
    apply add_le_add hlog
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
    have hh := annular_from_dp h h0 hb hδ hinit hdp 0 n
      (by simpa only [zero_add] using hn.trans hR)
    rw [zero_add] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hsmall : 2 * 2^n ≤ R := by unfold scale at hn; omega
    linarith [bubble_mono G hsmall, bubble_one G h0 (2 * 2^0)]
  · have hr : log R ≤ 16 + 4096 / c := by
      have hr' : (R : ℝ) ≤ 8 := by exact_mod_cast (show R ≤ 8 by omega)
      linarith [log_le_self (Nat.cast_nonneg (α := ℝ) R), show (0:ℝ) < 4096/c by positivity]
    apply (log_le_log (log_pos (by exact_mod_cast (show 1 < R by omega))) hr).trans
    exact hlog.trans (le_add_of_nonneg_right (by positivity))

end
end IsingLattice
