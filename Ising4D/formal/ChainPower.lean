import Ising4D.formal.Marker

/-!
# Weighted chains of marked sites

A chain has p marks and p+1 spin factors. The sum is over ordered
lists and allows repeated marks, including the original endpoints.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ) (P : Finset V) (w : V → ℝ)

def chainPower : ℕ → V → V → ℝ
  | 0, a, y => correlation G J (pair a y)
  | p+1, a, y => ∑ z ∈ P, w z * correlation G J (pair a z) * chainPower p z y

@[simp] theorem chainPower_zero (a y : V) :
    chainPower G J P w 0 a y = correlation G J (pair a y) := by rw [chainPower]

theorem chainPower_succ (p : ℕ) (a y : V) :
    chainPower G J P w (p+1) a y =
      ∑ z ∈ P, w z * correlation G J (pair a z) * chainPower G J P w p z y := by
  rw [chainPower]

theorem chainPower_nonneg (p : ℕ) (a y : V) (hJ : ∀ e, 0 ≤ J e)
    (hw : ∀ z ∈ P, 0 ≤ w z) : 0 ≤ chainPower G J P w p a y := by
  induction p generalizing a with
  | zero => rw [chainPower_zero]; exact correlation_nonneg G J _ hJ
  | succ p ih =>
    rw [chainPower_succ]
    exact sum_nonneg fun z hz =>
      mul_nonneg (mul_nonneg (hw z hz) (correlation_nonneg _ _ _ hJ)) (ih z)

end
end IsingCurrent
