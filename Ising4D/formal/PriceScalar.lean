import Ising4D.formal.PriceBubble

/-!
# Scalar loss estimates for the two terminal comparisons

Use cutoff A = farRadius(s)² and twice the bin count at s. This makes
the elementary exterior estimate small enough to absorb all constants
in front of the requested absolute error T(t)⁻³.
-/

namespace IsingLattice.Narrow
noncomputable section

open Filter Real Thermal Grid PalmEstimate Thermal.Physical
open scoped Topology

variable {b s t : ℝ}

def skipCost (b t s : ℝ) := discardBudget (betaC-s) irCost (markThreshold t)
  (smallRadius 1 t) (radius (b+15) t) (farRadius s ^ 2) (2*binCount s)

theorem skip_exterior :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      irCost/(↑(farRadius s ^ 2):ℝ)^2*chi (betaC-s) ≤ 1/T t^8 := by
  filter_upwards [price_time,earlier_distance 1 zero_lt_one,
    radius_power zero_lt_one (by norm_num : (1:ℝ)<2) 4,radius_bounds (by norm_num : (0:ℝ)<2)]
    with t ht h hpow hr s hs
  have hp := (ht s hs).valid.pos
  have h₁ : 1 ≤ (radius 2 t:ℝ) := by
    exact_mod_cast (show 1 ≤ radius 2 t by have := hr.1; omega)
  have h₂ : T t^4 ≤ (farRadius s:ℝ) :=
    (le_mul_of_one_le_left (by positivity) h₁).trans (hpow.trans (Nat.cast_le.mpr (h s hs.1 hs.2.1)))
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [← pow_mul] at h₃
  have h₄ : 0 < (farRadius s:ℝ) := (pow_pos hp _).trans_le h₂
  have h₅ := (ht s hs).outer
  push_cast
  rw [div_mul_eq_mul_div,pow_two ((farRadius s:ℝ)^2),← div_div]
  exact (div_le_div_of_nonneg_right h₅ (sq_nonneg _)).trans
    (one_div_le_one_div_of_le (pow_pos hp _) h₃)

theorem skip_weak :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      markThreshold t/2 *
        (81+625*(↑(2*binCount s):ℝ)+infiniteBubble (betaC-s)) ≤ 1/T t^8 := by
  filter_upwards [price_time,T_atTop.eventually_ge_atTop (6*rootFactor)] with t h hr s hs
  have hp := (h s hs).valid.pos
  have h₁ := (h s hs).bins
  have h₂ : infiniteBubble (betaC-s) ≤ T t ^ 2 := (h s hs).clock
  have h₃ := (h s hs).one
  have hq := markThreshold_pos hp
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_left
    (by linarith only [h₁,h₂] : 81+625*(2*(binCount s:ℝ))+infiniteBubble (betaC-s) ≤ 3*T t^2)
    (half_pos hq).le)
  rw [markThreshold,show (80:ℕ)=8+2+70 by decide,pow_add,pow_add]
  have ht : 6*rootFactor ≤ T t^70 := hr.trans (le_self_pow₀ h₃ (by decide))
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ T t ^ 8 * T t ^ 2 by positivity)]

theorem skip_estimate (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → skipCost b t s ≤ 3/T t^8 := by
  filter_upwards [skip_exterior,skip_weak,(Rapid.slab zero_lt_one
    (show 0 < b+15 by linarith)).le_neg 8] with t he hw ht s hs
  unfold skipCost discardBudget
  exact (add_le_add ht.2 (add_le_add (he s hs) (hw s hs))).trans_eq (by ring)

def bandMass (b t s : ℝ) := shellCost (b+10) * B s * relative t

theorem band_mass_estimate (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → 0 ≤ bandMass b t s ∧ bandMass b t s ≤ T t^3 := by
  filter_upwards [price_time,relative_zero.eventually_le_const zero_lt_one,
    T_atTop.eventually_ge_atTop (shellCost (b+10))] with t ht hr hf s hs
  have h₁ := (ht s hs).clock
  have h₂ := (ht s hs).large.trans (ht s hs).mono
  have h₃ := (ht s hs).valid.pos
  have h₄ := shellCost_pos (show 0 < b+10 by linarith)
  have h₅ : 0 ≤ relative t := by unfold relative width; positivity
  unfold bandMass
  refine ⟨by positivity,(mul_le_of_le_one_right (by positivity) hr).trans ?_⟩
  exact (mul_le_mul hf h₁ (zero_le_one.trans h₂) h₃.le).trans_eq (by ring)

end
end IsingLattice.Narrow
