import Ising4D.formal.RateGrid

/-!
# Discarded poles and the ordered boundary strip

For both prices the thermal cutoff on each long leg is chosen at s.
Its distance and the weak terminal threshold are fixed before taking
a volume limit. The thin strip has width R(385) and outer radius
R(330) exactly.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section

open Real Filter Charges Narrow PalmEstimate
open scoped Topology

variable {a b t : ℝ} {f : ℝ → ℝ}

def priorRadius (t : ℝ) := radius 330 t - radius 385 t

theorem near_rapid (ha : 0 < a) (hab : a < b) :
    Rapid (fun t => nearBudget irCost (radius b t) (radius a t)) := by
  have hi := irCost_pos
  apply ((Poly.const (show 0 ≤ 81*irCost^2 by positivity)).mul_rapid
    (Rapid.radius_ratio ha hab).square).bound
  filter_upwards [radius_bounds (ha.trans hab)] with t hr
  have h : 1 ≤ (radius b t:ℝ) := by exact_mod_cast (show 1 ≤ radius b t by have := hr.1; omega)
  unfold nearBudget
  refine ⟨by positivity,?_⟩
  have hm : 1+40*(radius b t:ℝ)*(radius b t+1) ≤ 81*(radius b t:ℝ)^2 := by nlinarith only [h]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hi.le)
    (div_nonneg hi.le (sq_nonneg (radius a t:ℝ)))).trans_eq ?_
  rw [div_pow]
  ring

theorem rapid_sqrt (h : Rapid f) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, f t + K / T t ^ 3 ≤ (√(B t))⁻¹ := by
  filter_upwards [h.budget K,relative_zero.eventually_le_const zero_lt_one,
    bubble_atTop.eventually_ge_atTop 1] with t ht hx hb
  have hp := zero_lt_one.trans_le hb
  have hu : √(B t) ≤ B t := by
    rw [Real.sqrt_le_iff]
    exact ⟨hp.le,le_self_pow₀ hb (by decide)⟩
  exact ht.trans ((div_le_div_of_nonneg_right hx hp.le).trans
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) hu
      |>.trans_eq (one_div _)))

theorem far_weak :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      2 * (irCost/(farRadius s:ℝ)^2*chi (betaC-s)) +
        threshold s * (81 + 625*(binCount s:ℝ) + B s) ≤ omitCost / T t ^ 3 := by
  filter_upwards [eventually_prefix (CutoffRange.eventually.and (coarse_upper Sliding.infrared)),
    CutoffRange.eventually] with t ht h s hs
  obtain ⟨hx,hu⟩ := ht s ⟨hs.1,hs.2.1⟩
  have he := add_le_add (mul_le_mul_of_nonneg_left (far_leg hx hu.1) zero_le_two)
    (weak_leg hx hu.2.1)
  rw [← mul_div_assoc,← add_div] at he
  have hi := irCost_pos
  have hc := coarse_budget Sliding.infrared
  have hw := weakCost_pos
  have hp : 0 ≤ omitCost := by unfold omitCost farCost; positivity
  exact he.trans (div_le_div_of_nonneg_left hp (pow_pos h.pos _)
    (pow_le_pow_left₀ h.pos.le (T_antitone hs.1 hs.2.1) _))

theorem bad_cost :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      badCost (betaC-s) irCost (threshold s) (radius 360 t) (radius 351 t)
        (farRadius s) (binCount s) ≤ (√(B t))⁻¹ := by
  have h := (Poly.const zero_le_two).mul_rapid (near_rapid
    (by norm_num : (0:ℝ)<351) (by norm_num : (351:ℝ)<360))
  filter_upwards [rapid_sqrt h omitCost,far_weak] with t ht hv s hs
  have hu := hv s hs
  change _ + threshold s * (81 + 625*(binCount s:ℝ) + infiniteBubble (betaC-s)) ≤ _ at hu
  unfold badCost
  linarith only [ht,hu]

theorem discard_cost :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      discardCost (betaC-s) irCost (threshold s) (radius 360 t) (radius 351 t)
        (farRadius s) (priorRadius t) (radius 385 t) (radius 340 t) (binCount s) ≤
        (√(B t))⁻¹ := by
  have h := (Poly.const zero_le_two).mul_rapid (near_rapid
    (by norm_num : (0:ℝ)<351) (by norm_num : (351:ℝ)<360))
  have h' := Rapid.strip (by norm_num : (0:ℝ)<330) (by norm_num : (0:ℝ)<340)
    (by norm_num : (0:ℝ)<385) (by norm_num : (4:ℝ)*340 < 385+3*330)
  filter_upwards [rapid_sqrt (h.add h') omitCost,far_weak,CutoffRange.eventually,
    eventually_prefix (bubble_atTop.eventually_ge_atTop 0)] with t ht hv hx hb s hs
  have hu := hv s hs
  have hn : 0 ≤ infiniteBubble (betaC-s) := hb s ⟨hs.1,hs.2.1⟩
  have hp := threshold_pos (hx.pos.trans_le (T_antitone hs.1 hs.2.1))
  have hy : 0 ≤ threshold s * (81 + 625*(binCount s:ℝ) + infiniteBubble (betaC-s)) := by positivity
  have hw : (priorRadius t:ℝ) ≤ radius 330 t := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hstrip : 1000*(radius 385 t:ℝ)*(priorRadius t:ℝ)^3*(irCost/(radius 340 t:ℝ)^2)^2 ≤
      stripTerm 330 340 385 t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hw 3) (by positivity)) (sq_nonneg _)
  change _ + threshold s * (81 + 625*(binCount s:ℝ) + infiniteBubble (betaC-s)) ≤ _ at hu
  unfold discardCost
  linarith only [ht,hu,hy,hstrip]

end
end IsingLattice.Thermal.Physical
