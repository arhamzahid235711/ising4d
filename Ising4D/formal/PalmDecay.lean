import Ising4D.formal.PalmScales

/-!
# Quantitative losses in the detector comparison

A single fixed comparison power suffices once the logarithmic gap
exceeds a fixed power of the outer log radius. The constants in
the threshold depend on the geometric estimates and on ε only.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

variable {D J H p q x y : ℝ} {l m N : ℕ}

theorem gap_exponential (hJ : 0 < J) (hK : 0 < K) (hε : 0 < ε) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hg : J^ε ≤ K*D)
    (hb : 20*(p+q)*K/ε ≤ J^(ε/2)) : J^p * exp (-(D/10)) ≤ 1/J^q := by
  have hu : (p+q)*log J ≤ D/10 := by
    have hx : 10*K*((p+q)*log J) ≤ K*D := by
      calc
        _ ≤ 10*K*((p+q)*(J^(ε/2)/(ε/2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (log_le_rpow_div hJ.le (half_pos hε)) (by positivity)) (by positivity)
        _ = (20*(p+q)*K/ε)*J^(ε/2) := by ring
        _ ≤ J^(ε/2)*J^(ε/2) := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = J^ε := by rw [← rpow_add hJ, add_halves]
        _ ≤ _ := hg
    have ht : K*(10*((p+q)*log J)) ≤ K*D := by linarith only [hx]
    linarith only [(mul_le_mul_left hK).mp ht]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (exp_pos _).ne',log_rpow hJ,log_exp,
    log_div one_ne_zero (by positivity),log_one,log_rpow hJ]
  linarith only [hu]

theorem ratio_half (hx : 0 < x) (hy : 0 < y) (hg : D/5 ≤ log y - log x) :
    (x/y)^((1:ℝ)/2) ≤ exp (-(D/10)) := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity),log_div hx.ne' hy.ne',log_exp]
  linarith only [hg]

theorem ratio_square (hx : 0 < x) (hy : 0 < y) (hD : 0 ≤ D)
    (hg : D/2 ≤ log y - log x) : (x/y)^2 ≤ exp (-(D/10)) := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_div hx.ne' hy.ne',log_exp]
  push_cast
  linarith only [hD,hg]

theorem terminal_cost (l : ℕ) (hr : 0 < r) (hχ : 0 < x)
    (hu : r ≤ U) (ht : (U:ℝ)^2 ≤ H*x) :
    (l:ℝ)^2/x ≤ H*(l/r)^2 := by
  have hy : (r:ℝ)^2 ≤ H*x :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hu) 2).trans ht
  rw [div_pow, ← mul_div_assoc,div_le_div_iff₀ hχ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg (l:ℝ))]

theorem decay_near (hL : 2 ≤ L) (h₁ : L < l) (h₂ : l ≤ r) (hr : r ≤ U)
    (hD : 0 ≤ D) (hj : 1 ≤ log r) (hgl : D/5 ≤ log l - log L)
    (hgr : D/2 ≤ log r - log l) (hχ : 0 < x) (ht : (U:ℝ)^2 ≤ H*x)
    (hH : 0 ≤ H) (hp : 0 ≤ p)
    (he : (log r)^p * exp (-(D/10)) ≤ 1/(log r)^q) :
    H*(log l)^p*((L:ℝ)/l)^((1:ℝ)/2) + H*(l:ℝ)^2/x ≤ (H+H^2)/(log r)^q := by
  have hx : (1:ℝ) ≤ l := by exact_mod_cast show 1 ≤ l by omega
  have hy : 0 < (L:ℝ) := by exact_mod_cast show 0 < L by omega
  have hz : 0 < (r:ℝ) := by exact_mod_cast show 0 < r by omega
  have hl := zero_lt_one.trans_le hx
  have h₃ := rpow_le_rpow (log_nonneg hx) (log_le_log hl (Nat.cast_le.mpr h₂)) hp
  have h₄ := ratio_half hy hl hgl
  have h₅ := ratio_square hl hz hD hgr
  have h₆ := (le_mul_of_one_le_left (exp_pos (-(D/10))).le (one_le_rpow hj hp)).trans he
  have ha := (mul_le_mul h₃ h₄ (by positivity) (zero_le_one.trans (one_le_rpow hj hp))).trans he
  have hb := (terminal_cost l (by omega) hχ hr ht).trans
    (mul_le_mul_of_nonneg_left (h₅.trans h₆) hH)
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith only [mul_le_mul_of_nonneg_left ha hH,mul_le_mul_of_nonneg_left hb hH]

theorem decay_far (hm : 0 < m) (hr : 0 < r) (hD : 0 ≤ D)
    (hg : D/2 ≤ log r - log m) (hH : 0 ≤ H)
    (he : (log r)^p * exp (-(D/10)) ≤ 1/(log r)^q) :
    H*(log r)^p*((m:ℝ)/r)^2 ≤ H/(log r)^q := by
  have hx := log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr)
  have h₁ := ratio_square (show (0:ℝ) < m by exact_mod_cast hm)
    (show (0:ℝ) < r by exact_mod_cast hr) hD hg
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (log r)^p)).trans he
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₂ hH]

theorem decay_arm (hH : 0 ≤ H) (hq : 0 ≤ q) (hr : 0 < log r) (hn : log r/2 ≤ log N) :
    H/(log N)^q ≤ H*2^q/(log r)^q := by
  have hu := rpow_le_rpow hr.le (show log r ≤ 2*log N by linarith) hq
  rw [mul_rpow (by norm_num) (by linarith : 0 ≤ log N)] at hu
  have ht := (half_pos hr).trans_le hn
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left hu hH

def comparisonCost (H q : ℝ) := 4*(H*2^q) + 8*((H+H^2)+H)

theorem decay_total (hJ : 0 < J) (hK : 0 < K)
    (hb : comparisonCost H (q+1)*K^q ≤ J) :
    4*(H*2^(q+1)/J^(q+1)) + 8*((H+H^2)/J^(q+1) + H/J^(q+1)) ≤ 1/(K*J)^q := by
  rw [← add_div,← mul_div_assoc,← mul_div_assoc,← add_div,
    div_le_div_iff₀ (by positivity) (by positivity),mul_rpow hK.le hJ.le,
    rpow_add hJ,rpow_one]
  unfold comparisonCost at hb
  linarith only [mul_le_mul_of_nonneg_right hb (rpow_pos_of_pos hJ q).le]

end
end IsingLattice.PalmEstimate
