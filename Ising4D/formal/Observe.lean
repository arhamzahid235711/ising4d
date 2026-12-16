import Ising4D.formal.Domination

/-!
# Estimates for signed tests of a single finite current

The source mass has total weight equal to its correlation. The inequalities
therefore keep this factor, including in a disconnected graph.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch

variable {E V : Type*} [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ) (A : Bits V)

theorem observe_mono (hJ : ∀ e, 0 ≤ J e) {F H : Counts E → ℝ} {L R : ℝ}
    (hF : ∀ n, |F n| ≤ L) (hH : ∀ n, |H n| ≤ R) (h : ∀ n, F n ≤ H n) :
    observe G J A F ≤ observe G J A H := by
  apply div_le_div_of_nonneg_right _ (Z_pos G J hJ).le
  exact (summable_observedRaw G J A F hF).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (h n) (mass_nonneg G J A hJ n))
    (summable_observedRaw G J A H hH)

theorem observe_mul_const (F : Counts E → ℝ) (c : ℝ) :
    observe G J A (fun n => F n * c) = observe G J A F * c := by
  rw [observe_eq_tsum, observe_eq_tsum, ← tsum_mul_right]
  simp only [mul_assoc]

theorem observe_const_mul (c : ℝ) (F : Counts E → ℝ) :
    observe G J A (fun n => c * F n) = c * observe G J A F := by
  simp only [mul_comm c, observe_mul_const]

theorem observe_const (c : ℝ) :
    observe G J A (fun _ => c) = correlation G J A * c := by
  simpa only [one_mul, observe_one] using observe_mul_const G J A (fun _ => 1) c

theorem observe_sub (F H : Counts E → ℝ) {L R : ℝ}
    (hF : ∀ n, |F n| ≤ L) (hH : ∀ n, |H n| ≤ R) :
    observe G J A (fun n => F n - H n) = observe G J A F - observe G J A H := by
  unfold observe observedRaw
  rw [← sub_div, ← (summable_observedRaw G J A F hF).tsum_sub
    (summable_observedRaw G J A H hH)]
  simp only [mul_sub]

theorem observe_abs_mono (hJ : ∀ e, 0 ≤ J e) {F H : Counts E → ℝ} {M : ℝ}
    (hH : ∀ n, |H n| ≤ M) (h : ∀ n, |F n| ≤ H n) :
    |observe G J A F| ≤ observe G J A H := by
  have hF (n : Counts E) : |F n| ≤ M :=
    (h n).trans ((le_abs_self _).trans (hH n))
  rw [abs_le]
  constructor
  · rw [neg_le, ← observe_neg]
    apply observe_mono G J A hJ (L := M) _ hH (fun n => (neg_le_abs _).trans (h n))
    intro n
    rw [abs_neg]
    exact hF _
  · exact observe_mono G J A hJ hF hH (fun n => (le_abs_self _).trans (h n))

theorem observe_abs_le (hJ : ∀ e, 0 ≤ J e) {F : Counts E → ℝ} {M : ℝ}
    (hF : ∀ n, |F n| ≤ M) :
    |observe G J A F| ≤ correlation G J A * M := by
  rw [← observe_const]
  exact observe_abs_mono G J A hJ (M := |M|) (fun _ => le_rfl) hF

end
end IsingCurrent
