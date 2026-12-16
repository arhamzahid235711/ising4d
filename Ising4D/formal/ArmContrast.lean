import Ising4D.formal.PrefixLaw

/-!
# Signed comparisons for a single split arm

The joint test reads two currents. When the exterior law is moved to
a different root, the inner counts are held fixed and the outer TV
price is multiplied by the actual short-arm mass. This estimate also
applies when a prefix of earlier markers is included in the test.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V] [Fintype V]
variable (G : Bonds E V) (J L : E → ℝ) (X Y : Set V) (a z : V) (h : V → ℝ)

omit [Fintype V] in
theorem terminalObserve_const_mul (c : ℝ) (Ψ : V → Counts E → ℝ) :
    terminalObserve G J X a h (fun y n => c * Ψ y n) =
      c * terminalObserve G J X a h Ψ := by
  rw [terminalObserve,terminalObserve,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [observe_const_mul,mul_left_comm]

omit [Fintype V] in
theorem terminalObserve_abs (Ψ : V → Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ y, 0 ≤ h y) {Z : ℝ} (hb : ∀ y n, |Ψ y n| ≤ Z) :
    |terminalObserve G J X a h Ψ| ≤ terminalRow G J X a h * Z := by
  rw [terminalObserve,terminalRow,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  rw [abs_mul,abs_of_nonneg (terminalWeight_nonneg hh X a y),mul_assoc]
  exact mul_le_mul_of_nonneg_left (observe_abs_le _ _ _ hJ (hb _))
    (terminalWeight_nonneg hh _ _ _)

theorem splitVisit_contrast (F H : V → Counts E → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hL : ∀ e, 0 ≤ L e) (hh : ∀ y, 0 ≤ h y)
    {U W R : ℝ} (hF : ∀ y n k, |F y n k| ≤ U) (hH : ∀ y n k, |H y n k| ≤ W)
    (hc : ∀ y n k, |F y n k - H y n k| ≤ R) :
    |splitVisit G J L X Y a z h (fun y _ => F y) -
      splitVisit G J L X Y a z h (fun y _ => H y)| ≤
        R * armMass G J L X Y a z h := by
  rw [splitVisit,splitVisit,armMass_eq_sum,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  have hw : 0 ≤ armWeight h X Y a y z :=
    mul_nonneg (terminalWeight_nonneg (fun _ => zero_le_one) _ _ _)
      (terminalWeight_nonneg hh _ _ _)
  rw [← mul_sub,abs_mul,abs_of_nonneg hw,mul_left_comm R]
  have hp := pairW_contrast G J L (pair a z) (pair z y) (F y) (H y) (fun _ _ => R)
    hJ hL (hF y) (hH y) (fun _ _ => le_refl |R|) (hc y)
  rw [pairW_const] at hp
  exact mul_le_mul_of_nonneg_left hp hw

/-- First-arm integral of a function that has already integrated out
the long arm at the chosen comparison root. -/
def shortIntegral (F : Counts E → ℝ) : ℝ :=
  terminalWeight (fun _ => 1) X a z * observe G J (pair a z) F

/-- Use a uniform comparison of the second law for each fixed n. The
factor P n can be a product of earlier markers from the first arm. -/
theorem splitVisit_move (P : Counts E → ℝ) (Ψ : V → Counts E → Counts E → ℝ)
    (H : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hL : ∀ e, 0 ≤ L e)
    (hh : ∀ y, 0 ≤ h y) (hP : ∀ n, |P n| ≤ 1)
    {Z W R : ℝ} (hb : ∀ y n k, |Ψ y n k| ≤ Z) (hH : ∀ n, |H n| ≤ W)
    (he : ∀ n, |terminalObserve G L Y z h (fun y k => Ψ y n k) - H n| ≤ R) :
    |splitVisit G J L X Y a z h (fun y _ n k => P n * Ψ y n k) -
      shortIntegral G J X a z (fun n => P n * H n)| ≤
        correlation G J (pair a z) * R := by
  let F := fun n => terminalObserve G L Y z h (fun y k => Ψ y n k)
  have hp {x c : ℝ} (n) (hx : |x| ≤ c) : |P n * x| ≤ c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hP n)).trans hx
  have hf (n) : |P n * F n| ≤ terminalRow G L Y z h * Z :=
    hp n (terminalObserve_abs G L Y z h _ hL hh (fun y k => hb y n k))
  have hg (n) : |P n * H n| ≤ W := hp n (hH n)
  have hdiff (n) : |P n * F n - P n * H n| ≤ R := by
    rw [← mul_sub]
    exact hp n (he n)
  rw [splitVisit_order G J X a h L Y z (fun y n k => P n * Ψ y n k) hL
    (fun y n k => hp n (hb y n k)),shortIntegral]
  simp only [terminalObserve_const_mul]
  rw [← mul_sub,abs_mul]
  have hm : |terminalWeight (fun _ => 1) X a z| ≤ 1 := by
    unfold terminalWeight
    split <;> simp
  apply (mul_le_of_le_one_left (abs_nonneg _) hm).trans
  have hu := observe_abs_le G J (pair a z) hJ hdiff
  rwa [observe_sub _ _ _ _ _ hf hg] at hu

end
end IsingCurrent
