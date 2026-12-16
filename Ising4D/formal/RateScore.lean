import Ising4D.formal.RateTime

/-!
# Multipliers of the ordered comparison error

The unbounded marked sum is first clipped at T⁶. The joint error
multiplied by this cutoff and the complementary second-moment cost
are both paid before using any lower comparison.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Charges Narrow PalmEstimate

open scoped Topology

variable {t s K : ℝ}

def scoreConstant := 7*(16*betaC+1)+2

def palmCap (K t : ℝ) :=
  2 * layerError t + 4 * (K * pathProfile (radius 385 t) (radius 375 t) +
    gapError 2 irCost (radius 363 t) (radius 360 t))

theorem palm_rapid (hK : 0 ≤ K) : Rapid (palmCap K) :=
  ((Poly.const zero_le_two).mul_rapid layer_rapid).add
    ((Poly.const (by norm_num : (0:ℝ) ≤ 4)).mul_rapid
      (((Poly.const hK).mul_rapid (Rapid.path (by norm_num : (0:ℝ)<375)
        (by norm_num : (375:ℝ)<385))).add
          (Rapid.gap (by norm_num : (0:ℝ)<360) (by norm_num : (360:ℝ)<363))))

theorem RateGrid.palm_bound (g : RateGrid t s) (K : ℝ) :
    g.grid.palmError K (radius 363 t) (radius 360 t) ≤ palmCap K t := by
  rw [PriceGrid.palmError,g.ir,g.row,g.inner]
  exact add_le_add (mul_le_mul_of_nonneg_left g.mass zero_le_two) le_rfl

theorem PriceTime.pin_small (h : PriceTime t s) :
    priceCap t * |B s - B t| ≤ (√(B t))⁻¹ := by
  rw [abs_of_nonneg (sub_nonneg.mpr h.mono)]
  have hp := h.valid.pos
  refine (mul_le_mul_of_nonneg_left (le_trans (sub_le_self _ (zero_le_one.trans h.large))
    h.clock) (by unfold priceCap; positivity : 0 ≤ priceCap t)).trans (le_trans ?_ h.short)
  rw [priceCap,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,one_mul,← pow_add]
  exact pow_le_pow_right₀ h.one (by decide)

theorem PriceTime.multiply (h : PriceTime t s) :
    T t ^ 6 * priceCap t ≤ (√(B t))⁻¹ := by
  have hp := h.valid.pos
  refine le_trans ?_ h.short
  rw [priceCap,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_one,one_mul,← pow_add]
  exact pow_le_pow_right₀ h.one (by decide)

theorem PriceTime.second (h : PriceTime t s) :
    (B s)^2 / T t ^ 6 ≤ (√(B t))⁻¹ := by
  have hp := h.valid.pos
  have hb := zero_le_one.trans (h.large.trans h.mono)
  refine le_trans ?_ h.short
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h.clock 2)
    (sq_nonneg _)).trans_eq (by ring)

theorem price_score (hK : 0 ≤ K) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ g : RateGrid t s,
      scoreError (betaC-s) (16*(betaC-s)+priceCap t) (T t ^ 6)
        (g.grid.palmError K (radius 363 t) (radius 360 t))
        (discardCost (betaC-s) irCost (threshold s) (radius 360 t) (radius 351 t)
          (farRadius s) (priorRadius t) (radius 385 t) (radius 340 t) (binCount s)) ≤
      scoreConstant * (√(B t))⁻¹ := by
  filter_upwards [price_time,palm_rapid hK 10,discard_cost] with t ht he hd s hs g
  have h := ht s hs
  have hp := h.valid.pos
  have hb := zero_lt_one.trans_le h.large
  have hu : g.grid.palmError K (radius 363 t) (radius 360 t) ≤ priceCap t :=
    (g.palm_bound K).trans ((le_div_iff₀ (pow_pos hp 10)).mpr he.2)
  have hβ := g.grid.start.temperature.1
  have hM : 0 ≤ 16*(betaC-s)+priceCap t := by unfold priceCap; positivity
  have hM' : 16*(betaC-s)+priceCap t ≤ 16*betaC+1 :=
    add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1.le) (by norm_num))
      (h.priceCap_le.trans ((div_le_one hb).mpr h.large))
  have hz := (mul_le_mul_of_nonneg_left hu (pow_pos hp 6).le).trans h.multiply
  have hx := (mul_le_mul_of_nonneg_left hz hM).trans (mul_le_mul_of_nonneg_right hM'
    (show 0 ≤ (√(B t))⁻¹ by positivity))
  have hy := (mul_le_mul_of_nonneg_left h.second hM).trans (mul_le_mul_of_nonneg_right hM'
    (show 0 ≤ (√(B t))⁻¹ by positivity))
  change _ * (infiniteBubble (betaC-s) ^ 2 / T t ^ 6) ≤ _ at hy
  unfold scoreError scoreConstant
  rw [div_eq_mul_inv] at hy ⊢
  linarith only [hd s hs,hx,hy]

end
end IsingLattice.Thermal.Physical
