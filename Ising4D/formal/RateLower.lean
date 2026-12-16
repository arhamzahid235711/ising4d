import Ising4D.formal.RateUpper
import Ising4D.formal.PinRadius

/-!
# The two shifted poles in the lower estimate

The exterior cut for this sum is R(400), strictly inside the
disconnection detector. Bound each exterior bubble by the increment
plus one square root. This permits an arbitrary sign for each
individual mark deficit and uses no symmetry of the earlier holes.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Charges Narrow PalmEstimate
open scoped Topology

variable {t s K H x y : ℝ}

def markSlack := (32 * betaC + 1) * (3*bubbleBudget irCost)

def meanAlpha (K t : ℝ) := K / (B t * √(B t))

def meanDelta (K t : ℝ) := K / B t ^ 2

def lowerCost (K t s : ℝ) :=
  lowerError (betaC-s) irCost (threshold s) (windowPrice t s)
    (meanAlpha (K+markSlack) t) (meanDelta K t)
    (radius 400 t) (radius 360 t) (radius 351 t) (farRadius s) (binCount s)
    (markSpan t) (radius 325 t) (B t)

def lowerConstant (K : ℝ) := 4*K + 16*(K+markSlack)

theorem markSlack_pos : 0 < markSlack := by
  have hb : 0 < bubbleBudget irCost := coarse_budget Sliding.infrared
  have hp := critical_point_bounds.1
  unfold markSlack
  positivity

theorem PriceTime.inc_nonneg (h : PriceTime t s) : 0 ≤ inc t s :=
  sub_nonneg.mpr ((one_le_div (zero_lt_one.trans_le h.large)).mpr h.mono)

theorem PriceTime.center (h : PriceTime t s) :
    B t * (inc t s + (√(B t))⁻¹) = B s - B t + √(B t) := by
  have hb := zero_lt_one.trans_le h.large
  rw [inc,mul_add,mul_sub,mul_div_cancel₀ _ hb.ne',mul_one]
  have hx : B t * (√(B t))⁻¹ = √(B t) := by
    rw [← div_eq_mul_inv,div_eq_iff (zero_lt_one.trans_le h.root).ne',
      ← pow_two,Real.sq_sqrt hb.le]
  rw [hx]

theorem PriceTime.exterior (h : PriceTime t s) {d : ℕ}
    (hu : |bubble (G (betaC-s)) d - B t| ≤ √(B t)) :
    exteriorSq (betaC-s) d ≤ B t * (inc t s + (√(B t))⁻¹) := by
  rw [h.center,exteriorSq]
  change B s - _ ≤ _
  linarith only [(abs_le.mp hu).1]

theorem shift_budget (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (x+y)*y + 4*(x+y)*(x+2*y) ≤ 16*(x^2+y) := by
  nlinarith only [sq_nonneg (x-y),sq_nonneg x,
    mul_le_of_le_one_right hy hy',hy]

theorem PriceTime.shifted (h : PriceTime t s) (hK : 0 ≤ K) (hH : K ≤ H)
    (hd : radius 400 t ≤ radius 360 t)
    (he : exteriorSq (betaC-s) (radius 360 t) ≤ B t * (inc t s + (√(B t))⁻¹))
    (hf : exteriorSq (betaC-s) (radius 400 t) ≤ B t * (inc t s + (√(B t))⁻¹))
    (hn : nearBudget irCost (radius 400 t) (radius 360 t) ≤ 1)
    (hf₀ : 0 ≤ exteriorSq (betaC-s) (radius 400 t)) :
    meanAlpha H t * exteriorSq (betaC-s) (radius 360 t) +
      meanDelta K t * markLossCost (betaC-s) irCost (radius 360 t) (radius 400 t) ≤
      16*H*budget t s := by
  let x := inc t s
  let y := (√(B t))⁻¹
  have hx : 0 ≤ x := h.inc_nonneg
  have hb := zero_lt_one.trans_le h.large
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 1 := inv_le_one_of_one_le₀ h.root
  have hb' : B t*y = √(B t) := by
    rw [show y = (√(B t))⁻¹ from rfl,← div_eq_mul_inv,
      div_eq_iff (zero_lt_one.trans_le h.root).ne',← pow_two,Real.sq_sqrt hb.le]
  have hu : nearBudget irCost (radius 400 t) (radius 360 t) ≤ B t*y :=
    hn.trans (h.root.trans_eq hb'.symm)
  have hv : exteriorSq (betaC-s) (radius 400 t) + nearBudget irCost (radius 400 t) (radius 360 t)
      ≤ B t * (x + 2*y) :=
    (add_le_add hf hu).trans_eq (by change B t*(x+y)+B t*y = _; ring)
  have h0 := hK.trans hH
  have h₁ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ meanAlpha H t by unfold meanAlpha; positivity)
  have h₂ : markLossCost (betaC-s) irCost (radius 360 t) (radius 400 t) ≤
      4*(B t*(x+y))*(B t*(x+2*y)) := by
    rw [markLossCost,min_eq_right hd]
    exact (mul_le_mul_of_nonneg_left hv (by positivity :
      0 ≤ 4*exteriorSq (betaC-s) (radius 400 t))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) (by positivity))
  have h₃ := (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ meanDelta K t by unfold meanDelta; positivity)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hH (sq_nonneg (B t)))
      (by positivity))
  refine (add_le_add h₁ h₃).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (shift_budget (x:=x) hy hy') h0).trans_eq
    (by change H * (16*(x^2+y)) = 16*H*(x^2+y); ring))
  change H / (B t * √(B t)) * (B t * (x+y)) +
    H / B t ^ 2 * (4 * (B t * (x+y)) * (B t * (x+2*y))) ≤ _
  rw [show H / (B t * √(B t)) = H * y / B t by unfold y; rw [div_eq_mul_inv]; ring]
  exact le_of_eq (by field_simp; ring)

theorem lower_price (hK : 0 ≤ K) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → windowPrice t s ≤ K / B t →
      lowerCost K t s ≤ lowerConstant K * budget t s := by
  filter_upwards [price_time,price_region,gradient_room,bad_cost,
    Temperature.radius_lt (by norm_num : (0:ℝ)<360) (by norm_num : (360:ℝ)<400),
    near_rapid (by norm_num : (0:ℝ)<360) (by norm_num : (360:ℝ)<400) 0,
    cutoff (by norm_num : (0:ℝ)<325),cutoff (by norm_num : (0:ℝ)<360),
    cutoff (by norm_num : (0:ℝ)<400)] with t ht hr hg hd hn hu hJ hR hl s hs hw
  have h := ht s hs
  have h₀ := hr s hs
  have hp := h₀.cut.subcritical
  have hm : 0 ≤ exteriorSq (betaC-s) (radius 400 t) := by
    simpa only [Finset.sum_empty] using squared_outside hp.1 hp.2.2 ∅
      (r := radius 400 t) (by simp)
  have hu' := hu.2
  rw [pow_zero,mul_one] at hu'
  have hj := h.shifted hK (le_add_of_nonneg_right markSlack_pos.le) hn.le
    (h.exterior (hR s hs)) (h.exterior (hl s hs)) hu' hm
  have hf : poleError (betaC-s) irCost (threshold s) (radius 360 t) (radius 351 t)
      (farRadius s) (binCount s) (markSpan t) (radius 325 t) (B t) ≤ 4 * √(B t) := by
    rw [poleError]
    linarith only [hJ s hs,h.outer,(hg s hs).1,hd s hs,h.root,inv_le_one_of_one_le₀ h.root]
  have hs' := (mul_le_mul_of_nonneg_left hf h₀.price_nonneg).trans
    (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [h.mul_root] at hs'
  have he := hs'.trans (mul_le_mul_of_nonneg_left (budget_majorant t s)
    (by positivity : 0 ≤ 4*K))
  rw [lowerCost,lowerError,add_assoc,lowerConstant,add_mul]
  exact add_le_add he hj

end
end IsingLattice.Thermal.Physical
