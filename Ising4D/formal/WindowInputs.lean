import Ising4D.formal.PriceMain
import Ising4D.formal.GestGExterior

/-!
# Discharge the warm and integrated exterior price inputs

Both comparisons use radii set by the warmer temperature. Only the
terminal weights and the untruncated Gibbs law vary across the window.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section

theorem warm_price : WarmPrice := by
  obtain ⟨W,hW,hw⟩ := Narrow.narrow_w_at (by norm_num : (0:ℝ)<385)
    (by norm_num : (385:ℝ)<395)
  exact ⟨W,hW.le,hw⟩

theorem outer_price : OuterPrice := by
  obtain ⟨K,hK,h⟩ := Gest.g_exterior
  exact ⟨K,hK.le,h⟩

end
end IsingLattice.Thermal.Physical
