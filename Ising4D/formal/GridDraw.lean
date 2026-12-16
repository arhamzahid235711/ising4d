import Ising4D.formal.GridTerminal
import Ising4D.formal.TerminalDraw

/-!
# Probability laws for the admissible unreduced endpoints

The rule is fixed at the centre o. Its row at another site need
not have mass one. For an admissible point source the stated lower
bound implies that division by the two-point function is legitimate.
-/

namespace IsingLattice.Grid

noncomputable section

open MeasureTheory Real Filter Cylinder Cylinder.Modified
open scoped Classical

variable {γ c₀ C₀ : ℝ} {o : Site} {M : ℕ} {h : Site → ℝ}

theorem Admissible.row (t : Admissible γ o M c₀ C₀ h)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (a : Site) : RowData γ a h := by
  rcases t with rfl | ⟨y,_,_,rfl⟩ | ⟨l,hl,_,rfl⟩
  · exact RowData.constant hγ hs a
  · exact RowData.fixed hγ a o y
  · exact RowData.tilt hγ a o l hl

theorem Admissible.unit (t : Admissible γ o M c₀ C₀ h)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hc : 0 < c₀) :
    HasSum (fun y => G γ (y-o) * h y) 1 := by
  rcases t with rfl | ⟨y,_,hp,rfl⟩ | ⟨l,hl,_,rfl⟩
  · simpa only [div_eq_mul_inv] using terminal_weights hγ hs o
  · apply fixedWeight_mass
    exact lt_of_le_of_ne (G_nonneg hγ _) (by
      intro h
      rw [← h,zero_mul,zero_mul] at hp
      exact not_le.mpr hc hp)
  · simpa only [sub_self,map_zero,exp_zero] using tiltWeight_row hγ l hl o o

theorem Admissible.probability (t : Admissible γ o M c₀ C₀ h)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hc : 0 < c₀) :
    IsProbabilityMeasure (draw γ o h) :=
  draw_probability (t.row hγ hs o) (t.unit hγ hs hc)

end
end IsingLattice.Grid
