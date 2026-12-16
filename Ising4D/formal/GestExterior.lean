import Ising4D.formal.PriceRestoreEvent
import Ising4D.formal.ChargeHeld

/-!
# Exterior detector with genuine outer deletions

Both roots use the original susceptibility denominator. The exterior
profile has the homogeneous strength on every surviving bond. The
detector tests failure of the exterior connection event.
-/

namespace IsingLattice.Gest

noncomputable section

open IsingCurrent Detector Charges Cylinder
open scoped Classical

def exterior (S : Finset Site) (β : ℝ) (W : Set Site) (a b : S) (C : Cut) : ℝ :=
  Price.tested (spinGraph S) (Modified.profile (varied β β W) S) a b
    (masked S W a (star β)) (masked S W b (star β))
    (opposite (Exterior (spinGraph S) (spinRadius S) C))

variable {S : Finset Site} {β : ℝ}

theorem masked_star_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (W : Set Site)
    (a : S) : ∀ y, 0 ≤ masked S W a (star β) y :=
  terminalWeight_nonneg (fun _ => star_nonneg hβ hs _) _ _

theorem exterior_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (W : Set Site)
    (a b : S) (C : Cut) : 0 ≤ exterior S β W a b C ∧ exterior S β W a b C ≤ 1 := by
  have hj := Modified.profile_nonneg (varied_nonneg hβ hβ W) S
  have ha := masked_star_nonneg hβ hs W a
  have hb := masked_star_nonneg hβ hs W b
  have h₀ := masked_star (S:=S) hβ hs (show β ∈ Set.Icc 0 β from ⟨hβ,le_rfl⟩) W
  exact ⟨Price.tested_nonneg _ _ _ _ _ _ hj ha hb _,
    (Price.tested_bound _ _ _ _ _ _ hj ha hb _).trans
      (mul_le_one₀ (h₀ a) (Simultaneous.amount_nonneg _ _ _ _ _ hj hb) (h₀ b))⟩

end
end IsingLattice.Gest
