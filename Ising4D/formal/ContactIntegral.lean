import Ising4D.formal.ContactContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact integrated deletion charge

The two weights are independent of the varied strength. The full
disconnection gives equality plus the isolated diagonal. With
nonnegative weights every finite-radius observation gives an upper bound.
-/

namespace IsingCurrent.Price
noncomputable section

open MeasureTheory ConnectedHit
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (β : ℝ) (p : V) (F : Set V) (h k : V → ℝ)

def globalCost : ℝ := ∫ u in (0 : ℝ)..β, contact G β p F h k u

def localCost (r : V → ℕ) (d : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..β, localContact G β p F h k r d u

theorem integrable_contact (hβ : 0 ≤ β) :
    IntervalIntegrable (contact G β p F h k) volume 0 β :=
  (contact_continuousOn G β p F h k hβ).intervalIntegrable_of_Icc hβ

theorem integrable_localContact (r : V → ℕ) (d : ℕ) (hβ : 0 ≤ β) :
    IntervalIntegrable (localContact G β p F h k r d) volume 0 β :=
  (localContact_continuousOn G β p F h k r d hβ).intervalIntegrable_of_Icc hβ

/-- Equation (chargeexact), with the isolated-site term explicit. -/
theorem chargeexact (hβ : 0 ≤ β) (hp : p ∉ F) :
    average h k (remaining G (fun _ => β) F) -
      average h k (remaining G (fun _ => β) (insert p F)) =
        globalCost G β p F h k + h p * k p := by
  have hd (x : ℝ) (hx : x ∈ Set.uIcc 0 β) := contact_deriv G β p F h k
    hβ (u := x) (by rw [Set.uIcc_of_le hβ] at hx; exact hx.1)
  rw [globalCost,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (integrable_contact G β p F h k hβ),incidentPath_top,contact_isolated G β p F h k hβ hp]
  ring

theorem globalCost_le_localCost (r : V → ℕ) (d : ℕ) (hβ : 0 ≤ β)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) :
    globalCost G β p F h k ≤ localCost G β p F h k r d :=
  intervalIntegral.integral_mono_on hβ (integrable_contact G β p F h k hβ)
    (integrable_localContact G β p F h k r d hβ)
    (fun _ hu => contact_le_local G β p F h k r d hβ hu.1 hh hk)

theorem charge_le_localCost (r : V → ℕ) (d : ℕ) (hβ : 0 ≤ β) (hp : p ∉ F)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) :
    average h k (remaining G (fun _ => β) F) -
      average h k (remaining G (fun _ => β) (insert p F)) ≤
        localCost G β p F h k r d + h p * k p := by
  rw [chargeexact G β p F h k hβ hp]
  exact add_le_add_right (globalCost_le_localCost G β p F h k r d hβ hh hk) _

end
end IsingCurrent.Price
