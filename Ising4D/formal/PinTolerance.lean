import Ising4D.formal.PinDiscard

/-!
# Tolerances for discarded poles and mixed terms

The estimates are uniform before a positive asymptotic slope for B is
known. Two distinct radii in the mixed term keep its cost quadratic in
the relative width, even when B grows very slowly.
-/

namespace IsingLattice.Narrow
noncomputable section
open Filter Real Thermal PalmEstimate Charges
open scoped Topology

variable {a b C : ℝ}

theorem Rapid.thin_budget (ha : 0 < a) (hab : a < b) :
    Rapid (fun t => nearBudget irCost (radius b t) (radius a t)) := by
  have hi := irCost_pos
  apply ((Poly.const (show 0 ≤ 81*irCost^2 by positivity)).mul_rapid
    (Rapid.radius_ratio ha hab).square).bound
  filter_upwards [radius_bounds (ha.trans hab)] with t h
  have hR : 1 ≤ (radius b t:ℝ) := by exact_mod_cast (show 1 ≤ radius b t by have := h.1; omega)
  have hb : 1+40*(radius b t:ℝ)*(radius b t+1) ≤ 81*(radius b t:ℝ)^2 := by
    nlinarith only [hR]
  unfold nearBudget
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hi.le)
    (show 0 ≤ irCost / (radius a t:ℝ)^2 by positivity)).trans_eq ?_⟩
  rw [div_pow]
  ring

theorem pole_omission (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, badCost (betaC-t) irCost (threshold t)
      (radius b t) (radius a t) (farRadius t) (binCount t) ≤ (relative t)^2 := by
  filter_upwards [CutoffRange.eventually,coarse_upper Sliding.infrared,
    T_atTop.eventually_ge_atTop (1+omitCost),width_top.eventually_ge_atTop 1,
    ((Poly.const (show (0:ℝ) ≤ 2 by norm_num)).mul_rapid (Rapid.thin_budget ha hab)) 3]
    with t ht hu hc hw hn
  have hp := ht.pos
  have hf := far_leg ht hu.1
  have hl := weak_leg ht hu.2.1
  have hm := (le_div_iff₀ (show 0 < T t^3 by positivity)).mpr hn.2
  calc
    _ ≤ (1+omitCost) / T t^3 := by
      unfold badCost omitCost
      rw [add_div,add_div,mul_div_assoc 2 farCost]
      change threshold t*(81+625*(binCount t:ℝ)+infiniteBubble (betaC-t)) ≤ _ at hl
      linarith only [hm,hl,hf]
    _ ≤ T t / T t^3 := div_le_div_of_nonneg_right hc (by positivity)
    _ = (1 / T t)^2 := by field_simp; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw hp.le) _

theorem tolerance (hC : 0 ≤ C) :
    ∀ᶠ t in 𝓝[>] 0, C / T t^2 ≤ relative t / B t := by
  filter_upwards [CutoffRange.eventually,coarse_upper Sliding.infrared,
    bubble_atTop.eventually (eventually_gt_atTop 0),
    width_top.eventually_ge_atTop (C*(3*bubbleBudget irCost))] with t ht hu hb hw
  have hp := ht.pos
  rw [relative,le_div_iff₀ hb,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp]
  rw [pow_two,← mul_assoc]
  apply (mul_le_mul_right hp).mpr
  have hu' : B t ≤ 3*bubbleBudget irCost*T t := hu.2.1
  linarith only [mul_le_mul_of_nonneg_left hu' hC,
    mul_le_mul_of_nonneg_right hw hp.le]

theorem pin_tolerance (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, pinCost (betaC-t) irCost (threshold t)
      (1/T t^3) (radius a t) (farRadius t) (binCount t) ≤ relative t / B t := by
  obtain ⟨C,hC,h⟩ := terminal_estimate ha
  filter_upwards [CutoffRange.eventually,h,tolerance (show 0 ≤ 1+2*C by positivity)]
    with t ht hc he
  have hp := ht.pos
  have h1 : 1 ≤ T t := by linarith only [ht.2.2.1]
  have hf : 1/T t^3 ≤ 1/T t^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  refine le_trans ?_ he
  rw [pinCost,add_div,mul_div_assoc 2 C]
  linarith only [hc,hf]

end
end IsingLattice.Narrow
