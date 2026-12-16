import Ising4D.formal.MomentAmbient
import Ising4D.formal.TerminalControl

/-!
# The two powered terminal rules as controlled rows

Both rules meet the same shifted-row interface as ordinary, fixed and
tilted terminals. Their denominators never depend on finite volume.
The scale r must have at most half the susceptibility inside its box.
-/

namespace IsingLattice.Endpoint
noncomputable section
open Finset
variable {β : ℝ} {r R : ℕ}

theorem shiftCost_mono (k r : ℕ) {u R : ℕ} (h : u ≤ R) :
    shiftCost k u ((r:ℝ)+1) ≤ shiftCost k R ((r:ℝ)+1) := by
  unfold shiftCost
  gcongr

theorem heavy_control (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    (o : Site) (hr : SmallBall β r) (hR : R ≤ r+1) :
    TerminalControl β o R (fun y => heavy i β (y-o))
      (fun z => shiftedRow β (heavy i β) (z-o))
      (8/chi β) 1 (9 * shiftCost 16 R ((r:ℝ)+1)) := by
  have hv (z) (hz : maxRadius (z-o) ≤ R) : (maxRadius (z-o) : ℝ) ≤ (r:ℝ)+1 := by
    exact_mod_cast hz.trans hR
  have h0 : shiftedRow β (heavy i β) (o-o) = 1 := by
    simpa only [sub_self,shiftedRow,add_zero] using (heavy_mass i hβ hs).tsum_eq
  refine ⟨fun y => heavy_nonneg i hβ hs (y-o),?_,h0.le,?_,?_⟩
  · exact fun z hz => shift_row_mass β _ o z (heavy_shift i hβ hs hr (hv z hz)).1
  · intro z hz
    rw [h0]
    exact (heavy_shift i hβ hs hr (hv z hz)).2.trans
      (mul_le_mul_of_nonneg_left (shiftCost_mono _ _ hz) (by norm_num))
  · exact fun y hy => heavy_near i hβ hs hr (hv y hy)

theorem light_control (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    (o : Site) (hr : SmallBall β r) (hR : R ≤ r+1) :
    TerminalControl β o R (fun y => light i β (y-o))
      (fun z => shiftedRow β (light i β) (z-o))
      (8/chi β) (27/20) ((9/10) * shiftCost 2 R ((r:ℝ)+1)) := by
  have hv (z) (hz : maxRadius (z-o) ≤ R) : (maxRadius (z-o) : ℝ) ≤ (r:ℝ)+1 := by
    exact_mod_cast hz.trans hR
  have h0 : shiftedRow β (light i β) (o-o) = 5/4 + (1/(10*height i β))*m2 i β := by
    simpa only [sub_self,shiftedRow,add_zero] using (light_mass i hβ hs).tsum_eq
  refine ⟨fun y => light_nonneg i hβ hs (y-o),?_,?_,?_,?_⟩
  · exact fun z hz => shift_row_mass β _ o z (light_shift i hβ hs hr (hv z hz)).1
  · simpa only [sub_self,shiftedRow,add_zero] using light_mass_bound i hβ hs
  · intro z hz
    rw [h0]
    exact (light_shift i hβ hs hr (hv z hz)).2.trans
      (mul_le_mul_of_nonneg_left (shiftCost_mono _ _ hz) (by norm_num))
  · exact fun y hy => light_near i hβ hs hr (hv y hy)

end
end IsingLattice.Endpoint
