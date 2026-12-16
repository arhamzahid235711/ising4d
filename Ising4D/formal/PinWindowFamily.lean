import Ising4D.formal.PricePin
import Ising4D.formal.RateTime

/-!
# Pin products for the smaller terminal threshold

The reference gap radii are chosen at t, while the pin is sampled
at deficit s. A lower threshold T(t)⁻⁸⁰ can be weakened to a fixed
inverse power of the logarithm at the gap endpoint.
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

theorem pin_window_threshold (a : ℝ) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, 1 ≤ (1/T t^80) * log (2+(radius a t:ℝ))^(160:ℝ) := by
  filter_upwards [radius_bounds ha,T_atTop.eventually_ge_atTop 16] with t h ht
  have hp : 0 < T t := by linarith
  have hr : 0 < (radius a t:ℝ) := by exact_mod_cast (show 0 < radius a t by have := h.1; omega)
  have hl := h.2.2.2.1.trans (log_le_log hr (le_add_of_nonneg_left zero_le_two))
  have hx : T t ≤ (log (2+(radius a t:ℝ)))^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ T t/4) hl 2)
    nlinarith only [mul_le_mul_of_nonneg_left ht hp.le]
  rw [show (160:ℝ) = ↑(160:ℕ) by norm_num,rpow_natCast,show (160:ℕ) = 2*80 by decide,
    pow_mul,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),one_mul]
  exact pow_le_pow_left₀ hp.le hx _

theorem pin_window (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      PinFamily (betaC-s) (radius b t) (radius a t)
        (logPrice (radius b t) (radius a t)) (1/T t^80) := by
  obtain ⟨J,hJ⟩ := pin_family (show 0 < 2/(b-a) from div_pos (by norm_num)
    (sub_pos.mpr hab)) (show (0:ℝ)<1/100 by norm_num) zero_lt_one (by norm_num : (0:ℝ) ≤ 160)
  filter_upwards [CutoffRange.eventually,grid_cutoff,radius_bounds ha,
    radius_bounds (ha.trans hab),Temperature.radius_lt ha hab,Temperature.radius_gap_le ha hab,
    (radius_log_top ha).eventually_ge_atTop J,pin_window_threshold a ha,
    (eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t ht hcut hu hv hr hg hj he hβ s hs
  have hM := uniform_cutoff (hcut.restrict ht.1.le hu.2.2.2.2.2) hs.2.1
  exact hJ hs.1 (hs.2.1.trans hβ) hM ((by decide : 1 ≤ 2).trans hv.1) hr hj hg
    (one_div_nonneg.mpr (pow_nonneg ht.pos.le 80)) he

end
end IsingLattice.Thermal.Physical
