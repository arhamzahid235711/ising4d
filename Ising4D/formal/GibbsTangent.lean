import Ising4D.formal.Hellinger

/-!
# An endpoint estimate for the current partition loss

Apply the spin Gibbs tangent inequality at each endpoint, always
testing the same geometric-mean profile. This uses only two-point
response and allows zero couplings throughout. No second derivative
of the pressure or logarithm of a coupling is needed.
-/

namespace IsingCurrent.Hellinger
noncomputable section
open CurrentSwitch Finset Real

variable {E V : Type*} [Fintype E] [DecidableEq V] [Fintype V]
variable (G : Bonds E V) (J K : E → ℝ)

theorem energy_increment :
    ∑ σ, spinProb G J σ * (energy G K σ - energy G J σ) =
      ∑ e, (K e - J e) * correlation G J (pair (G.left e) (G.right e)) := by
  simp only [energy, ← sum_sub_distrib, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← twoPoint_current, spinExpectation, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem log_probability (σ : Bits V) :
    log (spinProb G J σ) =
      energy G J σ - (log ((2:ℝ)^Fintype.card V) + log (Z G J 0)) := by
  have hz : 0 < Z G J 0 := by
    have h := spinPartition_pos G J
    rw [spinPartition_eq] at h
    exact pos_of_mul_pos_right h (by positivity)
  rw [spinProb,log_div (spinWeight_pos G J σ).ne' (spinPartition_pos G J).ne',
    spinWeight,log_exp,spinPartition_eq,log_mul (by positivity) hz.ne']

/-- Spin tangent inequality, with the counting factor cancelled. -/
theorem tangent :
    ∑ e, (K e - J e) * correlation G J (pair (G.left e) (G.right e)) ≤
      log (Z G K 0) - log (Z G J 0) := by
  have h (σ : Bits V) :
      spinProb G J σ * ((energy G K σ - energy G J σ) - (log (Z G K 0) - log (Z G J 0))) ≤
        spinProb G K σ - spinProb G J σ := by
    have hJ := spinProb_pos G J σ
    have hK := spinProb_pos G K σ
    have hl := log_le_sub_one_of_pos (div_pos hK hJ)
    rw [log_div hK.ne' hJ.ne', log_probability, log_probability] at hl
    have ht := mul_le_mul_of_nonneg_left hl hJ.le
    simp only [mul_sub, mul_div_cancel₀ _ hJ.ne', mul_one] at ht
    linarith only [ht]
  have hs := sum_le_sum (s := univ) (fun σ _ => h σ)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, spinProb_sum, one_mul, sub_self] at hs
  rw [← energy_increment]
  simp only [mul_sub, sum_sub_distrib]
  exact sub_nonpos.mp hs

omit [Fintype V] in
theorem ratio_log (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) :
    2 * (1 - ratio G J K) ≤ log (Z G J 0) + log (Z G K 0) - 2 * log (Z G (midpoint J K) 0) := by
  have h := log_le_sub_one_of_pos (ratio_pos G J K hJ hK)
  have hz := mul_pos (Z_pos G J hJ) (Z_pos G K hK)
  rw [show log (ratio G J K) = _ from log_div (Z_pos G _ (midpoint_nonneg J K)).ne'
    (sqrt_pos_of_pos hz).ne',log_sqrt hz.le,
    log_mul (Z_pos G J hJ).ne' (Z_pos G K hK).ne'] at h
  linarith only [h]

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem geometric_identity {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s - √(s*t)) * a + (t - √(s*t)) * b =
      (t - √(s*t)) * (b-a) + (√t - √s)^2 * a := by
  rw [sqrt_mul hs, sub_sq, sq_sqrt ht, sq_sqrt hs]
  ring

/-- Twice the loss of affinity, before division by any source correlation. -/
theorem ratio_cost (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) :
    2 * (1 - ratio G J K) ≤
      ∑ e, ((K e - midpoint J K e) *
        (correlation G K (pair (G.left e) (G.right e)) -
         correlation G J (pair (G.left e) (G.right e))) +
        (√(K e) - √(J e))^2 * correlation G J (pair (G.left e) (G.right e))) := by
  apply (ratio_log G J K hJ hK).trans
  have h₀ := tangent G J (midpoint J K)
  have h₁ := tangent G K (midpoint J K)
  have he := add_le_add h₀ h₁
  rw [← sum_add_distrib] at he
  apply le_trans (b := -(∑ e, ((midpoint J K e - J e) *
      correlation G J (pair (G.left e) (G.right e)) + (midpoint J K e - K e) *
      correlation G K (pair (G.left e) (G.right e))))) (by linarith only [he])
  rw [← sum_neg_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro e _
  rw [midpoint, ← geometric_identity (hJ e) (hK e)]
  ring

theorem distance_le (A : Bits V) (hJ : ∀ e, 0 ≤ J e) (hJK : J ≤ K) {M ε : ℝ}
    (hM : correlation G K A ≤ M) (hε : 2 * (1 - ratio G J K) ≤ ε) :
    ∑' n, square (W G J A) (W G K A) n ≤
      correlation G K A - correlation G J A + M * ε := by
  have hK (e : E) := (hJ e).trans (hJK e)
  have hg := midpoint_bounds J K hJ hJK
  have h₀ := correlation_mono G J _ A hJ hg.1
  have h₁ := (correlation_mono G _ K A (midpoint_nonneg J K) hg.2).trans hM
  have h₂ := mul_le_mul h₁ hε (mul_nonneg zero_le_two
    (sub_nonneg.mpr (ratio_le_one G J K hJ hK))) ((correlation_nonneg G K A hK).trans hM)
  rw [(distance G J K A hJ hK).tsum_eq]
  linarith only [h₀,h₂]

/-- Variation against an arbitrary bounded test. The normalising mass M
can be any upper bound at the stronger profile. -/
theorem observe_sq_le (A : Bits V) (hJ : ∀ e, 0 ≤ J e) (hJK : J ≤ K) {M ε d : ℝ}
    (hM : correlation G K A ≤ M) (hε : 2 * (1 - ratio G J K) ≤ ε)
    (hd : correlation G K A - correlation G J A ≤ d)
    (F : Counts E → ℝ) (hF : ∀ n, |F n| ≤ 1) :
    (observe G J A F - observe G K A F)^2 ≤ 4 * M * (d + M * ε) := by
  have hK (e : E) := (hJ e).trans (hJK e)
  have hs := distance G J K A hJ hK
  have hd' := (distance_le G J K A hJ hJK hM hε).trans (add_le_add_right hd _)
  rw [observe_eq_tsum, observe_eq_tsum]
  apply (test_sq_le (W_nonneg G J A hJ) (W_nonneg G K A hK)
    (hasSum_W G J A) (hasSum_W G K A) hs.summable.hasSum F hF).trans
  have hm := (correlation_mono G J K A hJ hJK).trans hM
  exact mul_le_mul (by linarith only [hm,hM]) hd' (tsum_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (by norm_num) ((correlation_nonneg G K A hK).trans hM))

end
end IsingCurrent.Hellinger
