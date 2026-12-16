import Ising4D.formal.PriceScalar

/-!
# Absorption of all absolute mark errors

The split is used at cap T^12 with absolute error T^-24. The same
boundedness argument applies to both the terminal step and the
restricted annulus at the colder temperature.
-/

namespace IsingLattice.Narrow
noncomputable section

open Filter Real Thermal Grid PalmEstimate Thermal.Physical
open scoped Topology

variable {t s b : ℝ}

theorem price_product {T E H : ℝ} (hT : 1 ≤ T) (he : 0 ≤ E) (hE : E ≤ 1/T^12)
    (hH : H ≤ T^3) : H * E ≤ 1/T^8 := by
  have hp := zero_lt_one.trans_le hT
  apply (mul_le_mul hH hE he (pow_nonneg hp.le _)).trans
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_add]
  exact pow_le_pow_right₀ hT (by decide)

theorem price_finish {T K : ℝ} (hT : 1 ≤ T) (hK : K ≤ T) :
    K * (1/T^8) ≤ 1/T^3 := by
  have hp := zero_lt_one.trans_le hT
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hK (pow_nonneg hp.le 3)).trans
    ((show T*T^3 = T^4 by ring).trans_le (pow_le_pow_right₀ hT (by decide)))

theorem side_absorb (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      sideBudget (betaC-s) rootFactor (markFee b t) (T t^12) (1/T t^24)
        (bandMass b t s) (skipCost b t s) ≤ 1/T t^3 := by
  filter_upwards [price_time,T_atTop.eventually_ge_atTop (15*rootFactor),
    (Rapid.markFee hb).le_neg 12,band_mass_estimate hb,skip_estimate hb]
    with t h ht hE hH hD s hs
  have hp := (h s hs).valid.pos
  have hT := (h s hs).one
  have hn : 0 ≤ infiniteBubble (betaC-s) := zero_le_one.trans
    ((h s hs).large.trans (h s hs).mono)
  have h₁ : T t^12 * (1/T t^24) ≤ 1/T t^8 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← pow_add]
    exact pow_le_pow_right₀ hT (by decide)
  have h₂ : (1/T t^12) * (6*infiniteBubble (betaC-s)^2) ≤ 6 * (1/T t^8) := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hn (h s hs).clock 2) (by norm_num : (0:ℝ) ≤ 6))
      (show 0 ≤ 1/T t^12 by positivity)).trans_eq
    field_simp
    ring
  have h₃ := price_product hT hE.1 hE.2 (hH s hs).2
  apply le_trans _ (price_finish hT ht)
  unfold sideBudget
  rw [show 15 * rootFactor * (1/T t^8) = rootFactor * (15 * (1/T t^8)) by ring]
  apply mul_le_mul_of_nonneg_left _ rootFactor_pos.le
  rw [mul_comm (markFee b t)]
  have hd := hD s hs
  rw [show 3/T t^8 = 3*(1/T t^8) by ring] at hd
  linarith only [h₁,h₂,h₃,hd]

theorem cross_absorb (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      crossBudget rootFactor (pairFee b t) irCost (bandMass b t s) (skipCost b t s)
        (smallRadius 1 t) (radius (b+15) t) ≤ 1/T t^3 := by
  filter_upwards [price_time,T_atTop.eventually_ge_atTop (5*rootFactor^2),
    (Rapid.pairFee hb).le_neg 12,band_mass_estimate hb,skip_estimate hb,
    (Rapid.noise zero_lt_one (by linarith : 0 < b+15)).le_neg 12]
    with t h ht hE hH hD hN s hs
  have hT := (h s hs).one
  have h₁ := price_product hT hE.1 hE.2 (hH s hs).2
  have h₂ := price_product hT hN.1 hN.2 (hH s hs).2
  apply le_trans _ (price_finish hT ht)
  unfold crossBudget
  rw [show 5 * rootFactor^2 * (1/T t^8) = rootFactor^2 * (5 * (1/T t^8)) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hd := hD s hs
  rw [show 3/T t^8 = 3*(1/T t^8) by ring] at hd
  linarith only [h₁,h₂,hd]

end
end IsingLattice.Narrow
