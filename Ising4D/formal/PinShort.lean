import Ising4D.formal.NarrowStep

/-!
# Smaller radii at the displaced mark

A radius with logarithm T/a for fixed a > 4 is separated by a linear
logarithmic gap from the windows at the contact site. Rounding costs
at most one unit of that gap.
-/

namespace IsingLattice
noncomputable section
open Filter Real Thermal PalmEstimate
open scoped Topology

def Charges.shortRadius (a t : ℝ) := rounded (T t/a)

namespace Narrow
open Charges

variable {a b : ℝ}

theorem short_bounds (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, 2 ≤ shortRadius a t ∧
      T t/a - 1 ≤ log (shortRadius a t) ∧ log (shortRadius a t) ≤ T t/a := by
  filter_upwards [T_atTop.eventually_ge_atTop a] with t h
  exact rounded_log ((one_le_div ha).mpr h)

theorem short_top (ha : 0 < a) : Tendsto (shortRadius a) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [short_bounds ha,T_atTop.eventually_ge_atTop (((n:ℝ)+1)*a)] with t h ht
  have hx := (le_div_iff₀ ha).mpr ht
  have hp : 0 < (shortRadius a t:ℝ) := by exact_mod_cast (show 0 < shortRadius a t by
    have := h.1; omega)
  exact_mod_cast (show (n:ℝ) ≤ shortRadius a t by
    linarith only [hx,h.2.1,log_le_sub_one_of_pos hp])

theorem Rapid.short_to_radius (ha : 5 ≤ a) (hb : 0 < b) :
    Rapid (fun t => (shortRadius a t:ℝ)/radius b t) := by
  apply (Rapid.exp (by norm_num : (0:ℝ)<1/20) zero_lt_one).bound
  filter_upwards [short_bounds (by linarith only [ha] : 0 < a),radius_bounds hb,
    CutoffRange.eventually] with t h k ht
  have hp : 0 < (shortRadius a t:ℝ) := by exact_mod_cast (show 0 < shortRadius a t by
    have := h.1; omega)
  have hq : 0 < (radius b t:ℝ) := by exact_mod_cast (show 0 < radius b t by have := k.1; omega)
  refine ⟨by positivity,?_⟩
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_div hp.ne' hq.ne',
    Real.log_exp,rpow_one]
  linarith only [h.2.2,k.2.2.2.1,div_le_div_of_nonneg_left ht.pos.le (by norm_num) ha]

theorem short_order_radius (ha : 5 ≤ a) (hb : 0 < b) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, n*shortRadius a t ≤ radius b t := by
  filter_upwards [(Rapid.short_to_radius ha hb).small (n:ℝ),radius_bounds hb] with t h k
  have hq : 0 < (radius b t:ℝ) := by exact_mod_cast (show 0 < radius b t by have := k.1; omega)
  rw [← mul_div_assoc,div_le_iff₀ hq,one_mul] at h
  exact_mod_cast h

theorem Rapid.short_ratio (ha : 0 < a) (hab : a < b) :
    Rapid (fun t => (shortRadius b t:ℝ)/shortRadius a t) := by
  have hc := half_pos (sub_pos.mpr (one_div_lt_one_div_of_lt ha hab))
  apply (Rapid.exp hc zero_lt_one).bound
  filter_upwards [short_bounds ha,short_bounds (ha.trans hab),
    T_atTop.eventually_ge_atTop (1/((1/a-1/b)/2))] with t h k ht
  have hp : 0 < (shortRadius a t:ℝ) := by exact_mod_cast (show 0 < shortRadius a t by
    have := h.1; omega)
  have hq : 0 < (shortRadius b t:ℝ) := by exact_mod_cast (show 0 < shortRadius b t by
    have := k.1; omega)
  refine ⟨by positivity,?_⟩
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_div hq.ne' hp.ne',
    Real.log_exp,rpow_one]
  simp only [div_eq_mul_inv] at h k ⊢
  have hw := (div_le_iff₀ hc).mp ht
  simp only [div_eq_mul_inv] at hw
  linarith only [h.2.1,k.2.2,hw]

theorem short_order (ha : 0 < a) (hab : a < b) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, n*shortRadius b t ≤ shortRadius a t := by
  filter_upwards [(Rapid.short_ratio ha hab).small (n:ℝ),short_bounds ha] with t h k
  have hq : 0 < (shortRadius a t:ℝ) := by exact_mod_cast (show 0 < shortRadius a t by
    have := k.1; omega)
  rw [← mul_div_assoc,div_le_iff₀ hq,one_mul] at h
  exact_mod_cast h

theorem Poly.short_crossing (ha : 2 ≤ a) :
    Poly (fun t => crossingLog (shortRadius a t)) := by
  apply (Poly.clock.pow 8).bound
  filter_upwards [short_bounds (by linarith only [ha] : 0 < a),CutoffRange.eventually] with t h ht
  have h₁ : (2:ℝ) ≤ shortRadius a t := by exact_mod_cast h.1
  have h₂ : (shortRadius a t:ℝ)+2 ≤ 2*(shortRadius a t:ℝ) := by linarith
  have h₃ := log_le_log (by positivity) h₂
  rw [log_mul (by norm_num) (by linarith)] at h₃
  refine ⟨(crossingLog_pos _).le,?_⟩
  apply pow_le_pow_left₀ (log_nonneg (by linarith : (1:ℝ) ≤ shortRadius a t+(2:ℝ)))
  linarith only [h₃,h.2.2,ht.2.2.1,log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num),
    div_le_div_of_nonneg_left ht.pos.le (by norm_num) ha]

theorem Rapid.short_path (ha : 2 ≤ a) (hab : a < b) :
    Rapid (fun t => pathProfile (shortRadius b t) (shortRadius a t)) :=
  ((Poly.short_crossing ha).pow 2).mul_rapid
    (Rapid.short_ratio (by linarith only [ha]) hab).sqrt

end Narrow
end
end IsingLattice
