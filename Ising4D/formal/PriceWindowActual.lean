import Ising4D.formal.PriceInputs

/-!
# The two price estimates in the physical window

The geometric constants are fixed before choosing either temperature.
For the resulting ranges of t and s the volume threshold is uniform
in the roots, interpolation parameter and both outer radii.
-/

namespace IsingLattice.Narrow
noncomputable section

open Filter Real Thermal Grid PalmEstimate Thermal.Physical
open scoped Topology

variable {a b : ℝ}

theorem physical_price (ha : 0 < a) (hab : a < b) :
    ∃ C, 0 < C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))),
      ∀ᶠ S : Finset Site in atTop,
        BandControl S (betaC-s) (bandMass b t s) (C*relative t) (1/T t^3) hγ hs
          (radius (b+60) t) (radius (b+50) t) (smallRadius 1 t)
          (radius (b+10) t) (radius a t) := by
  have hb := ha.trans hab
  obtain ⟨J,hJ,hpath⟩ := path_scales
  obtain ⟨U,hU,hg⟩ := mark_gains hb hJ.le
  refine ⟨scaleLead U b,scaleLead_pos hU hb,?_⟩
  filter_upwards [price_scales ha hab,price_root_eventually,price_time,hg,
    pin_window (b+30) (b+40) (by linarith) (by linarith),
    Gest.palm_split (show 0 < b+15 by linarith) (show b+15 < b+50 by linarith)
      (↑(24:ℕ)),eventually_prefix CutoffRange.eventually,side_absorb hb,cross_absorb hb]
    with t h hr ht hU' hpin hsplit hc hside hcross s hw hγ hs
  have hp := (ht s hw).valid.pos
  have hB := zero_lt_one.trans_le ((ht s hw).large.trans (ht s hw).mono)
  have hub := sub_le_self betaC hw.1.le
  have g : MarkScale betaC (betaC-s) 2 irCost (radius (b+55) t) (radius (b+52) t)
      (smallRadius 2 t) (smallRadius 1 t) (radius (b+15) t) :=
    ⟨h.originGap,h.localGap,hγ,hub,h.room,h.width⟩
  have hm := hsplit s hw.1 hw.2.1 hγ hs
  rw [rpow_natCast] at hm
  obtain ⟨ha',hA⟩ := bin_cover (hc s ⟨hw.1,hw.2.1⟩)
  have hA' : farRadius s ^ 2 ≤ 2^(2*binCount s) := by
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left hA 2
  obtain ⟨hz,hz'⟩ := hU' s hw
  obtain ⟨hr',h₁,hd,hi⟩ := h.inner
  have hτ := one_div_pos.mpr hB
  have he : 0 ≤ pinFee b t := (exp_pos _).le
  exact uniform_price g (hr s hw) hs (hpin s hw)
    (one_div_pos.mpr (pow_pos hp 80)) he (hpath _ _ h.small.1 h.small.2)
    hJ.le h.small.2 h.near h.holes hr' h₁ hd hi h.outer.1 h.outer.2
    h.shell.1 h.shell.2 (pow_pos ha' 2) hA' hτ (div_nonneg hU.le hB.le)
    hz hz' (pow_pos hp 12) hm (scaleLead_eq b t hB).le (hside s hw) (hcross s hw)

/-- Restricted annular charge for the comparison of two temperatures.
No hypothesis about the limiting slope of the spin bubble is used. -/
theorem gest_prices :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))),
      ∀ᶠ S : Finset Site in atTop, Gest.PricesAt C t (betaC-s) hγ hs S := by
  obtain ⟨C,hC,h⟩ := physical_price (a:=385) (b:=395) (by norm_num) (by norm_num)
  refine ⟨C,hC.le,?_⟩
  have h₁ : (395:ℝ)+10 = 405 := by norm_num
  have h₂ : (395:ℝ)+50 = 445 := by norm_num
  have h₃ : (395:ℝ)+60 = 455 := by norm_num
  filter_upwards [h,restricted_band (by norm_num : (0:ℝ)<300)
      (by norm_num : (300:ℝ)<405),radius_order (by norm_num : (0:ℝ)<300)
      (by norm_num : (300:ℝ)<330) 2,radius_order (by norm_num : (0:ℝ)<330)
      (by norm_num : (330:ℝ)<385) 2,radius_order (by norm_num : (0:ℝ)<385)
      (by norm_num : (385:ℝ)<405) 2,micro_order zero_lt_one (by norm_num : (0:ℝ)<405) 2]
    with t hu hband hR hr hw hn s hs hγ hg
  filter_upwards [hu s hs hγ hg] with S hc
  rw [h₁,h₂,h₃] at hc
  have ht : spinSum S (betaC-s) (band S (radius 405 t) (radius 300 t)) ≤ bandMass 395 t s := by
    rw [bandMass,h₁]
    exact (band_inside S _ (by omega)).trans (hband s hs)
  have ht' : band S (radius 385 t) (radius 330 t) ⊆ band S (radius 405 t) (radius 300 t) :=
    fun _ hz => ⟨lt_of_le_of_lt (by omega) hz.1,hz.2.trans (by omega)⟩
  exact hc _ _ (by omega) (by omega) ((spinSum_mono _ ht').trans ht) ht

end
end IsingLattice.Narrow
