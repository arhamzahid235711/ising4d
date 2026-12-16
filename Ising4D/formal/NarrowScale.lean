import Ising4D.formal.PriceStep
import Ising4D.formal.GridTransmission

/-!
# Integer windows a fixed multiple of T^(1/100) below T/2

Every radius is rounded down after exponentiation. The estimates
keep a unit of slack in each logarithm and use the ordinary spin
bubble at the actual temperature.
-/

namespace IsingLattice.Narrow

noncomputable section

open Filter Real Thermal PalmEstimate
open scoped Topology

variable {t a b c x : ℝ}

def width (t : ℝ) : ℝ := T t ^ ((1:ℝ)/100)

def relative (t : ℝ) : ℝ := width t / T t

def radius (a t : ℝ) : ℕ := rounded (T t/2 - a*width t)

theorem width_top : Tendsto width (𝓝[>] 0) atTop :=
  (tendsto_rpow_atTop (show (0:ℝ)<1/100 by norm_num)).comp T_atTop

theorem relative_eq (h : 0 < T t) : relative t = T t ^ (-(99:ℝ)/100) := by
  rw [relative,width,show -(99:ℝ)/100 = 1/100 - 1 by norm_num,rpow_sub h,rpow_one]

theorem relative_zero : Tendsto relative (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0:ℝ)<99/100 by norm_num)).comp T_atTop
  refine h.congr' ?_
  filter_upwards [CutoffRange.eventually] with t ht
  rw [relative_eq ht.pos,Function.comp_apply,neg_div]

theorem width_small (a : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, a*width t ≤ T t := by
  have h : Tendsto (fun t => a * relative t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using relative_zero.const_mul a
  filter_upwards [CutoffRange.eventually,h.eventually_lt_const zero_lt_one] with t ht ha
  rw [relative,← mul_div_assoc,div_lt_iff₀ ht.pos,one_mul] at ha
  exact ha.le

theorem log_small (a : ℝ) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] 0, a*log (T t) ≤ T t ^ c := by
  filter_upwards [CutoffRange.eventually,
    T_atTop.eventually (eventually_power (half_pos hc) (max 0 a / (c/2)))] with t h hp
  have hw : 0 ≤ log (T t) := by linarith only [h.2.2.2.1]
  have hx := h.pos
  calc
    _ ≤ max 0 a * (T t ^ (c/2)/(c/2)) :=
      mul_le_mul (le_max_right _ _) (log_le_rpow_div hx.le (half_pos hc)) hw (le_max_left _ _)
    _ = (max 0 a/(c/2)) * T t ^ (c/2) := by ring
    _ ≤ T t^(c/2) * T t^(c/2) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [← rpow_add hx,add_halves]

theorem relative_square (a : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, (a*relative t)^2 * B t ≤ 1 := by
  filter_upwards [CutoffRange.eventually,coarse_upper Sliding.infrared,
    T_atTop.eventually (eventually_power (show (0:ℝ)<98/100 by norm_num)
      (a^2 * (3*bubbleBudget irCost)))] with t ht hh he
  have h := ht.pos
  rw [mul_pow,relative_eq h,← rpow_mul_natCast h.le,
    show -(99:ℝ)/100 * ↑(2:ℕ) = -(98/100+1) by norm_num,rpow_neg h.le,
    rpow_add h,rpow_one]
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left hh.2.1 (sq_nonneg a)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he h.le)

theorem radius_bounds (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, 2 ≤ radius a t ∧
      T t/2 - a*width t - 1 ≤ log (radius a t) ∧
      log (radius a t) ≤ T t/2 - a*width t ∧
      T t/4 ≤ log (radius a t) ∧ log (radius a t) ≤ T t/2 ∧ radius a t ≤ rho t := by
  filter_upwards [CutoffRange.eventually,width_small (4*(a+1)),
    width_top.eventually_ge_atTop 1,log_small (100/a) (show (0:ℝ)<1/100 by norm_num)]
    with t ht ha' hw hl
  change 100/a * log (T t) ≤ width t at hl
  have hp : 100*log (T t) ≤ a*width t := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha,mul_comm (width t)] at hl
    exact hl
  obtain ⟨hr,h₁,h₂⟩ := rounded_log (show 1 ≤ T t/2-a*width t by
    linarith only [hw,ha',ht.2.2.1])
  refine ⟨hr,h₁,h₂,?_,?_,?_⟩
  · unfold radius
    linarith only [hw,h₁,ha']
  · unfold radius
    linarith only [h₂,mul_nonneg ha.le (zero_le_one.trans hw)]
  · exact Nat.floor_mono (Real.exp_le_exp.mpr (sub_le_sub_left hp _))

theorem radius_log_top (ha : 0 < a) :
    Tendsto (fun t => log (radius a t)) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro z
  filter_upwards [radius_bounds ha,T_atTop.eventually_ge_atTop (4*z)] with t h hh
  exact le_trans (by linarith : z ≤ T t/4) h.2.2.2.1

theorem radius_top (ha : 0 < a) : Tendsto (radius a) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro z
  filter_upwards [radius_bounds ha,(radius_log_top ha).eventually_ge_atTop (z:ℝ)] with t h hh
  have hh' : (z:ℝ) ≤ radius a t := by
    have hp : 0 < (radius a t : ℝ) := by exact_mod_cast show 0 < radius a t by have := h.1; omega
    linarith only [hh,log_le_sub_one_of_pos hp]
  exact_mod_cast hh'

theorem radius_gap (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0,
      (b-a)/2 * width t ≤ logGap (radius b t) (radius a t) := by
  filter_upwards [radius_bounds ha,radius_bounds (ha.trans hab),width_small (4*(b-a)),
    width_top.eventually_ge_atTop (2/(b-a))] with t h k hu hv
  have hx := (div_le_iff₀ (sub_pos.mpr hab)).mp hv
  exact le_min (by linarith only [h.2.1,k.2.2.1,hx]) (by linarith only [h.2.2.2.1,hu])

theorem radius_order (ha : 0 < a) (hab : a < b) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, n * radius b t ≤ radius a t := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n:ℝ) := by positivity
  have hd : 0 < (b-a)/2 := half_pos (sub_pos.mpr hab)
  filter_upwards [radius_bounds ha,radius_bounds (ha.trans hab),radius_gap ha hab,
    width_top.eventually_ge_atTop (log (n:ℝ)/((b-a)/2))] with t h k hg he
  rw [div_le_iff₀ hd,mul_comm] at he
  exact_mod_cast ratio_from_log (by have := k.1; omega : 0 < radius b t)
    (by have := h.1; omega : 0 < radius a t) hn' (he.trans (hg.trans (min_le_left _ _)))

end
end IsingLattice.Narrow
