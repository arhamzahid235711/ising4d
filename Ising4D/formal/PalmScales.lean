import Ising4D.formal.PalmPower

/-!
# Integer radii for the two component detectors

Choose the outer detector radius even, so its half is exactly the
exterior cutoff used by the arm comparison. Rounding costs at most
two units of log radius. Throughout this file J denotes log r and
D denotes the smaller of the two available log gaps.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

variable {x y D : ℝ} {m N : ℕ}

/-- Integer truncation after exponentiation. -/
def rounded (x : ℝ) := ⌊exp x⌋₊

theorem rounded_log (hx : 1 ≤ x) :
    2 ≤ rounded x ∧ x - 1 ≤ log (rounded x) ∧ log (rounded x) ≤ x := by
  have he : 2 ≤ exp x := by linarith only [add_one_le_exp x,hx]
  have h₁ : (rounded x : ℝ) ≤ exp x := Nat.floor_le (exp_pos _).le
  have h₂ : exp x < (rounded x : ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : 2 ≤ rounded x := by
    by_contra! ht
    have h : (rounded x : ℝ) ≤ 1 := by exact_mod_cast show rounded x ≤ 1 by omega
    linarith
  have h₄ : 0 < (rounded x : ℝ) := by exact_mod_cast show 0 < rounded x by omega
  refine ⟨h₃,?_,by simpa using log_le_log h₄ h₁⟩
  have h₅ : exp x ≤ 2*(rounded x : ℝ) := by linarith only [he,h₂]
  have h₆ := log_le_log (exp_pos _) h₅
  rw [log_exp,log_mul (by norm_num) h₄.ne'] at h₆
  linarith only [h₆,log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

theorem ratio_from_log (hm : 0 < m) (hr : 0 < r) (hc : 0 < x)
    (hx : log x ≤ log r - log m) : x*m ≤ (r:ℝ) := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hc.ne' (by positivity)]
  exact le_sub_iff_add_le.mp hx

theorem lt_from_log (hm : 0 < m) (hr : 0 < r) (hx : log m < log r) : m < r := by
  exact_mod_cast (log_lt_log_iff (by positivity : 0 < (m:ℝ))
    (by positivity : 0 < (r:ℝ))).mp hx

/-- D denotes the original observation gap. At least one fifth of it remains for each comparison. -/
theorem detector_scales (hL : 2 ≤ L) (hr : 2*L ≤ r) (hD : 40 ≤ logGap L r) :
    ∃ l N : ℕ, L < l ∧ l < N ∧ 32*(2*N) ≤ r ∧
      log r/2 ≤ log N ∧ logGap L r/5 ≤ logGap l N ∧
      logGap L r/5 ≤ log l - log L ∧ logGap L r/2 ≤ log r - log (2*N) := by
  let J := log r
  let D := logGap L r
  have hg : D ≤ J/2 := min_le_right _ _
  have hh : D ≤ J - log L := min_le_left _ _
  have hD' : 40 ≤ D := hD
  have h₂ := log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  let l := rounded (J-3*D/4)
  let N := rounded (J-D/2-log 2)
  obtain ⟨hl,hl₁,hl₂⟩ := rounded_log (show 1 ≤ J-3*D/4 by linarith)
  obtain ⟨hn,hn₁,hn₂⟩ := rounded_log (show 1 ≤ J-D/2-log 2 by linarith)
  change J-3*D/4-1 ≤ log l at hl₁
  change log l ≤ J-3*D/4 at hl₂
  change J-D/2-log 2-1 ≤ log N at hn₁
  change log N ≤ J-D/2-log 2 at hn₂
  change 2 ≤ l at hl
  change 2 ≤ N at hn
  have h₁ : D/5 ≤ log l - log L := by linarith only [hh,hl₁,hD']
  have h₃ : D/5 ≤ log N - log l := by linarith only [hl₂,hn₁,hD',h₂]
  have h₄ : J/2 ≤ log N := by linarith only [hn₁,hg,hD',h₂]
  have hn' : 0 < (N:ℝ) := by exact_mod_cast show 0 < N by omega
  have h₅ : D/2 ≤ J - log (2*(N:ℝ)) := by
    rw [log_mul (by norm_num) hn'.ne']
    linarith only [hn₂]
  have h₆ : D/2 ≤ J - log (↑(2*N) : ℝ) := by push_cast; exact h₅
  refine ⟨l,N,lt_from_log (by omega) (by omega) (by linarith only [h₁,hD']),
    lt_from_log (by omega) (by omega) (by linarith only [h₃,hD']),?_,h₄,
    le_min h₃ (by linarith only [h₄,hg,hD']),h₁,h₅⟩
  have h₇ : log 32 ≤ D/2 := by
    rw [show (32:ℝ) = 2^(5:ℕ) by norm_num,log_pow]
    push_cast
    linarith only [h₂,hD']
  exact_mod_cast ratio_from_log (show 0 < 2*N by omega) (show 0 < r by omega)
    (show (0:ℝ)<32 by norm_num) (h₇.trans h₆)

end
end IsingLattice.PalmEstimate
