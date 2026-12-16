import Ising4D.formal.PinShort
import Ising4D.formal.SquareInverse

/-!
# Local inverse at all finitely many displaced marks

The temperature s may be closer to criticality than t. The reciprocal
cost is compared to B(t) using the smaller common box from SquareInverse.
Only a lower-tail estimate enters. The finite-volume threshold is chosen
after t, s and the retained set.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Real Charges Narrow PalmEstimate IsingCurrent Price
open scoped Topology

theorem pin_inverse :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ F : Finset Site, ∀ᶠ S : Finset Site in atTop, ∀ v : S, v.val ∈ F →
        pairInverse (markRef S (betaC-s) v (rounded (T t/20))) ≤ U/B t := by
  obtain ⟨K,hK,hpath⟩ := path_scales
  obtain ⟨U,hU,hu⟩ := square_mean
  have hp := Rapid.short_path (by norm_num : (2:ℝ)≤20) (by norm_num : (20:ℝ)<512)
  have hd := Poly.bubble.mul_rapid ((Poly.const (show 0 ≤ 2*K by positivity)).mul_rapid hp)
  refine ⟨U+1+1,by positivity,?_⟩
  filter_upwards [price_time,price_region,hu,hd 0,square_scales,
    short_order (by norm_num : (0:ℝ)<20) (by norm_num : (20:ℝ)<512) 1]
    with t ht hr h hp' ha he s hs F
  have hw := ht s hs
  have hb := zero_lt_one.trans_le hw.large
  obtain ⟨hβ,hc,hg⟩ := (hr s hs).cut.subcritical
  rw [one_mul] at he
  have hx := hpath (sqLow t) (rounded (T t/20)) ha.low_pos he
  have hy : 2*(K*pathProfile (sqLow t) (rounded (T t/20))) ≤ 1/B t := by
    rw [le_div_iff₀ hb,mul_comm,← mul_assoc 2 K]
    simpa only [pow_zero,mul_one] using hp'.2
  filter_upwards [mark_inverse_eventually hx hK.le he hβ hg hc F (one_div_pos.mpr hb)]
    with S hi v hv
  rw [add_div,add_div]
  exact (hi v hv).trans (add_le_add (add_le_add (h s hs) hy) le_rfl)

end
end IsingLattice.Thermal.Physical
