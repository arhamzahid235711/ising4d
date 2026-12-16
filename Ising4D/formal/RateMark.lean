import Ising4D.formal.RateLower
import Ising4D.formal.PinBudget

/-!
# The remaining price input for a physical temperature window

All assertions about the unnormalised signed deficit are kept
separate. The deterministic products, local detectors, price
normalisations and thermodynamic error are discharged here.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Charges Narrow PalmEstimate
open scoped Topology

variable {t s K H : ℝ}

def WindowRemainder (K t s : ℝ) (c y : Site) :=
  PinRemainderAt (betaC-s) (threshold s) (1/T t^2) (meanDelta K t) c y
    (radius 360 t) (farRadius s) (radius 395 t) (radius 385 t) (radius 400 t)

def WindowLower (K t s : ℝ) (c y : Site) :=
  UniformLower (betaC-s) (threshold s) (windowPrice t s) (meanAlpha (K+markSlack) t)
    (meanDelta K t) c y (radius 360 t) (farRadius s) (radius 400 t)

theorem alpha_budget (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      16*(betaC-s) * (pinError irCost (threshold s) H (layerError t)
        (radius 385 t) (radius 375 t) + layerError t) + 1 / T t ^ 2 ≤
          meanAlpha (K+markSlack) t := by
  have hp := Rapid.pin_error_shifted (by norm_num : (0:ℝ)<375)
    (by norm_num : (375:ℝ)<385) hH layer_rapid 2
  filter_upwards [price_time,price_region,coarse_upper Sliding.infrared,layer_rapid 2,hp]
    with t ht hv h he hp' s hs
  have hi := ht s hs
  have hj := hv s hs
  have hu := hi.valid.pos
  have hb := zero_lt_one.trans_le hi.large
  have hr := zero_lt_one.trans_le hi.root
  have h' := hp' s hj.cut.pos (by linarith only [hu,hs.2.2])
  have hg := hj.cut.subcritical
  have hx := mul_le_mul (mul_le_mul_of_nonneg_left hg.2.1 (by norm_num : (0:ℝ) ≤ 16))
    (add_le_add h'.2 ((le_div_iff₀ (pow_pos hu 2)).mpr he.2))
    (add_nonneg h'.1 he.1) (mul_nonneg (by norm_num) (hg.1.trans hg.2.1))
  refine le_trans (add_le_add hx le_rfl) ?_
  have hB : B t ≤ 3*bubbleBudget irCost*T t := h.2.1
  have hA := (mul_le_mul hB hi.upper hr.le (hb.le.trans hB))
  have hc : 0 ≤ 32*betaC+1 := by have := critical_point_bounds.1; positivity
  rw [meanAlpha,markSlack]
  calc
    _ = (32*betaC+1) / T t^2 := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hA hc,mul_nonneg hK (sq_nonneg (T t))]

theorem lower_marks (hK : 0 ≤ K) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ c y : Site,
      WindowRemainder K t s c y → WindowLower K t s c y := by
  obtain ⟨H,hH,hpath⟩ := path_scales
  filter_upwards [price_region,pin_products (by norm_num : (0:ℝ)<365)
    (by norm_num : (365:ℝ)<375),alpha_budget hK hH.le,
    radius_bounds (by norm_num : (0:ℝ)<385),layer_rapid 0]
    with t ht hp hu hr he s hs c y h
  have hv := ht s hs
  have hβ := hv.cut.subcritical
  have hr' := hr.1
  have h' := hv.inner
  have hg := hpath (radius 385 t) (radius 375 t) (by omega) (by omega)
  exact PinRemainderAt.lower h (hp s hs) (sub_pos.mpr hv.cut.2.1) hβ.2.2
    (Sliding.infrared_at hβ.1 hβ.2.1) he.1 (threshold_pos hv.cut.pos) hg hβ.2.1
    hv.localJ hv.inner hv.shift hv.outer (hu s hs)

end
end IsingLattice.Thermal.Physical
