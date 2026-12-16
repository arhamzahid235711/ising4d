import Ising4D.formal.RateScore

/-!
# Both ordered upper errors on the physical window

The price cap first multiplies the full bubble increment. The spin
cutoffs, the gradient correction and the clipped test are then paid
separately. No derivative of the limiting bubble density is used.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Charges Narrow PalmEstimate
open scoped Topology

variable {t s K H : ℝ}

def windowPrice (t s : ℝ) := w (betaC-s) (radius 395 t) (radius 385 t)

def windowLoss (t s : ℝ) := windowPrice t s * (B s - B t)

def upperConstant (K : ℝ) := 1 + 7 * (K+1) + scoreConstant

def upperCost (g : RateGrid t s) (H : ℝ) :=
  gridError (betaC-s) irCost (priceCap t) (threshold s) (T t ^ 6)
    (g.grid.palmError H (radius 363 t) (radius 360 t))
    (radius 395 t) (radius 385 t) (markSpan t) (radius 360 t)
    (radius 325 t) (radius 351 t) (farRadius s) (priorRadius t) (radius 340 t) (binCount s)
    (windowPrice t s) (B t)

theorem PriceRegion.price_nonneg (h : PriceRegion t s) : 0 ≤ windowPrice t s :=
  markMean_nonneg h.cut.subcritical.1 h.cut.subcritical.2.2 _ _

theorem PriceTime.mul_root (h : PriceTime t s) (c k : ℝ) :
    k / B t * (c * √(B t)) = c * k * (√(B t))⁻¹ := by
  have hb := zero_lt_one.trans_le h.large
  have hp := zero_lt_one.trans_le h.root
  field_simp
  trans c * k * (√(B t)) ^ 2
  · ring
  rw [Real.sq_sqrt hb.le]

theorem upper_price (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ g : RateGrid t s,
      windowPrice t s ≤ K / B t → upperCost g H ≤ upperConstant K * budget t s := by
  filter_upwards [price_time,price_region,price_score hH,gradient_room,
    cutoff (by norm_num : (0:ℝ)<325),cutoff (by norm_num : (0:ℝ)<360)]
    with t ht hr he hg hJ hR s hs g hw
  have h := ht s hs
  have hv := hr s hs
  have hp := h.valid.pos
  have hb := zero_lt_one.trans_le h.large
  have hc : 0 ≤ priceCap t := by unfold priceCap; positivity
  have hx : windowPrice t s + priceCap t ≤ (K+1)/B t := by
    rw [add_div]
    exact add_le_add hw h.priceCap_le
  have hm : |bubble (G (betaC-s)) (radius 360 t) - B t| +
      2*(bubble (G (betaC-s)) (radius 325 t) - bubble (G (betaC-s)) (radius 360 t)) +
      2*(250*irCost^2*(2*(markSpan t:ℝ)+1)/radius 325 t) ≤ 7*√(B t) := by
    linarith only [hR s hs,(abs_le.mp (hR s hs)).1,(abs_le.mp (hJ s hs)).2,(hg s hs).2,h.root]
  have hu := mul_le_mul_of_nonneg_left hm (add_nonneg hv.price_nonneg hc)
  have hk := hu.trans (mul_le_mul_of_nonneg_right hx (by positivity))
  rw [h.mul_root] at hk
  have ho : 0 ≤ upperConstant K := by
    have := critical_point_bounds.1
    unfold upperConstant scoreConstant
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget_majorant t s) ho)
  unfold upperCost gridError upperConstant
  change |windowPrice t s + priceCap t - windowPrice t s| * |B s - B t| +
    (windowPrice t s + priceCap t) * _ + _ ≤ _
  rw [add_sub_cancel_left,abs_of_nonneg hc]
  linarith only [h.pin_small,hk,he s hs g]

end
end IsingLattice.Thermal.Physical
