import Ising4D.formal.WindowRemainder
import Ising4D.formal.WindowStep
import Ising4D.formal.WindowW

/-!
# One loss and three losses for the actual lattice laws

The doubled comparison can be read without the temperature recurrence.
Both quantities use a common encounter price, so their difference after
multiplication by three also has a bound independent of that price.
-/

namespace IsingLattice.Thermal.Physical

noncomputable section
open Filter Narrow Depleted
open scoped Classical Topology

theorem actual_response :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ a b : Site, Separated t a b → PriceResponse C t s a b := by
  obtain ⟨W,hW,hw⟩ := window_w395
  obtain ⟨D,hD,hd⟩ := actual_remainder
  obtain ⟨C,hC,h⟩ := price_response (add_nonneg hW.le hD)
  refine ⟨C,hC,?_⟩
  filter_upwards [hw,hd,h,price_region,price_time] with t hp hr he hu ht s hs a b hab
  refine he s hs a b hab ((hp s hs).1.trans ?_) ?_
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hD)
      (zero_le_one.trans (ht s hs).large)
  intro z hz
  exact (hr s hs z 0 (by rw [sub_zero]; exact (hab z hz).1)).mono
    (hu s hs).cut.subcritical.1 (le_add_of_nonneg_left hW.le)

theorem actual_triple_defect :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ a b : Site, Separated t a b →
      |1 - survivor t s a b - 3 * freeInteraction (betaC-s) a b ∅| ≤ C * budget t s := by
  obtain ⟨C,hC,h⟩ := actual_response
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [h] with t ht s hs a b hab
  have hq := ht s hs a b hab
  obtain ⟨h₁,h₂⟩ := abs_le.mp hq.thermal
  obtain ⟨h₃,h₄⟩ := abs_le.mp hq.quartic
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end
end IsingLattice.Thermal.Physical
