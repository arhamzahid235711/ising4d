import Ising4D.formal.PointwiseVisit
import Ising4D.formal.CJNSplit

/-!
# Unconditional many-visit estimates on finite Ising graphs

The coefficient hypotheses for the arbitrary weighted, pointwise
and spatially varying estimates all follow from the actual current
model. Only the original nonnegative bond couplings and nonnegative
test weights remain as assumptions.
-/

namespace IsingCurrent

open Finset
open scoped Classical
noncomputable section

variable {E V Ω : Type*} [Fintype E] [Fintype V] [DecidableEq V] [Fintype Ω]
variable (G : Bonds E V) (J : E → ℝ) (a y : V) {p : ℕ}

theorem many_visit_weighted_actual (hJ : ∀ e, 0 ≤ J e) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (z : Ω → Fin p → V) :
    ∃ π : Equiv.Perm (Fin p), (∑ ω, w ω * visitMass G J a y (z ω)) ≤
      ((2*p+1).factorial : ℝ) * ∑ ω, w ω * pathProduct G J a y (z ω) π := by
  obtain ⟨_,hc,hl⟩ := CJN.coefficients G J hJ
  exact many_visit_weighted hJ w hw z hc (hl a y)

theorem many_visit_actual (hJ : ∀ e, 0 ≤ J e) (z : Fin p → V) :
    ∃ π : Equiv.Perm (Fin p), visitMass G J a y z ≤
      ((2*p+1).factorial : ℝ) * pathProduct G J a y z π := by
  obtain ⟨_,hc,hl⟩ := CJN.coefficients G J hJ
  exact many_visit hJ z hc (hl a y)

/-- Equation (manyvisit), including repetitions and p = 0. -/
theorem many_visit_sum_actual (hJ : ∀ e, 0 ≤ J e) (z : Fin p → V) :
    visitMass G J a y z ≤
      ((2*p+1).factorial : ℝ) * ∑ π : Equiv.Perm (Fin p), pathProduct G J a y z π := by
  obtain ⟨_,hc,hl⟩ := CJN.coefficients G J hJ
  exact many_visit_sum hJ z hc (hl a y)

theorem many_visit_spatial_actual (hJ : ∀ e, 0 ≤ J e) (w : Fin p → V → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) :
    ∃ π : Equiv.Perm (Fin p), (∑ z : Fin p → V, (∏ i, w i (z i)) * visitMass G J a y z) ≤
      ((2*p+1).factorial : ℝ) *
        ∑ z : Fin p → V, (∏ i, w i (z i)) * pathProduct G J a y z π := by
  obtain ⟨_,hc,hl⟩ := CJN.coefficients G J hJ
  exact many_visit_spatial hJ w hw hc (hl a y)

end
end IsingCurrent
