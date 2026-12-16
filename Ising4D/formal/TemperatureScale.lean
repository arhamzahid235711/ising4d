import Ising4D.formal.FreezeGap
import Ising4D.formal.NarrowScale
import Ising4D.formal.PalmActual

/-!
# Costs at integer radii exp(T/2 − a T^(1/100))

All estimates hold for every fixed positive a. The transfer compares
to any smaller temperature deficit s, with no bound on T(s).
-/

namespace IsingLattice.Temperature
noncomputable section
open Real Filter PalmEstimate Thermal Narrow
open scoped Classical Topology

variable {a b K P t : ℝ}

theorem radius_lt (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, radius b t < radius a t := by
  filter_upwards [radius_bounds (ha.trans hab),radius_order ha hab 2] with t h hi
  have := h.1
  omega

theorem radius_gap_le (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0,
      (log (radius a t))^((1:ℝ)/100) ≤ (2/(b-a))*logGap (radius b t) (radius a t) := by
  filter_upwards [CutoffRange.eventually,radius_bounds ha,radius_gap ha hab] with t ht hr hg
  have h₁ := rpow_le_rpow (log_natCast_nonneg _) (hr.2.2.2.2.1.trans
    (half_le_self ht.pos.le)) (show 0 ≤ (1:ℝ)/100 by norm_num)
  apply h₁.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hab)]
  unfold width at hg
  linarith only [hg]

theorem grid_rate (ha : 0 < a) (hab : a < b) (P : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, Grid.logPrice (radius b t) (radius a t) ≤ 1/(T t)^P := by
  let c := Grid.decayRate * ((b-a)/2)^((1:ℝ)/4)
  have hd : 0 < (b-a)/2 := half_pos (sub_pos.mpr hab)
  have hc : 0 < c := mul_pos Grid.decayRate_pos (rpow_pos_of_pos hd _)
  filter_upwards [radius_gap ha hab,CutoffRange.eventually,
    log_small (P/c) (show (0:ℝ) < 1/100*(1/4) by norm_num)] with t hg ht hp
  have h := ht.pos
  rw [rpow_mul h.le] at hp
  have h' := rpow_le_rpow (mul_nonneg hd.le (rpow_nonneg h.le _)) hg
    (show 0 ≤ (1:ℝ)/4 by norm_num)
  rw [mul_rpow hd.le (show 0 ≤ (T t)^((1:ℝ)/100) from rpow_nonneg h.le _)] at h'
  have h'' := mul_le_mul_of_nonneg_left h' Grid.decayRate_pos.le
  rw [← mul_assoc] at h''
  rw [div_mul_eq_mul_div,div_le_iff₀ hc,mul_comm _ c] at hp
  have hy := hp.trans h''
  rw [Grid.logPrice,← log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_div one_ne_zero (by positivity),log_one,log_rpow h]
  linarith only [hy]

theorem radius_rate (ha : 0 < a) (hP : 0 ≤ P) :
    ∀ᶠ t in 𝓝[>] 0, 1/(log (radius a t))^(P+1) ≤ 1/(T t)^P := by
  filter_upwards [CutoffRange.eventually,radius_bounds ha,
    (radius_log_top ha).eventually_ge_atTop ((4:ℝ)^P)] with t ht hr hh
  have hl := lt_of_lt_of_le (by positivity : (0:ℝ) < 4^P) hh
  have h := ht.pos
  apply one_div_le_one_div_of_le (by positivity)
  rw [rpow_add hl,rpow_one]
  have hs : T t ≤ log (radius a t)*4 := by linarith only [hr.2.2.2.1]
  exact (rpow_le_rpow h.le hs hP).trans
    ((mul_rpow (z := P) hl.le (by norm_num : (0:ℝ) ≤ 4)).le.trans
      (mul_le_mul_of_nonneg_left hh (by positivity)))

theorem deficit_rate (P : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, t ≤ 1/(T t)^P := by
  filter_upwards [CutoffRange.eventually,log_small P zero_lt_one] with t h hh
  have hp := h.pos
  rw [rpow_one] at hh
  rw [← log_le_log_iff h.1 (by positivity),log_div one_ne_zero (by positivity),
    log_one,log_rpow hp]
  have ht : log t = - T t := by simp [T]
  linarith only [hh,ht]

theorem path_rate (ha : 0 < a) (hab : a < b) (hk : 0 ≤ K) (P : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, K*pathProfile (radius b t) (radius a t) ≤ 1/(T t)^P := by
  have hd : 0 < (b-a)/2 := half_pos (sub_pos.mpr hab)
  filter_upwards [radius_gap ha hab,CutoffRange.eventually,
    radius_bounds ha,radius_bounds (ha.trans hab),T_atTop.eventually_ge_atTop (K*2^16),
    log_small ((2*(P+17))/((b-a)/2)) (show (0:ℝ)<1/100 by norm_num)]
    with t hg ht hr hr' hk' hp
  have h := ht.pos
  have h₁ := path_profile_upper (L := radius b t) hk le_rfl hr.1
  have h₂ := rpow_le_rpow (log_natCast_nonneg _) (hr.2.2.2.2.1.trans
    (half_le_self h.le)) (Nat.cast_nonneg (α := ℝ) 16)
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hk' h₂
    (rpow_nonneg (log_natCast_nonneg _) _) h.le) (by positivity)).trans
  have hv (n : ℕ) (hn : 2 ≤ n) : (0:ℝ) < n := by
    exact_mod_cast (by omega : 0 < n)
  have hx := hv _ hr.1
  have hy := hv _ hr'.1
  rw [div_mul_eq_mul_div,div_le_iff₀ hd,mul_comm _ ((b-a)/2)] at hp
  have hz := (hp.trans hg).trans (min_le_left _ _)
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
    (by positivity),log_mul h.ne' (by positivity),log_rpow h,log_rpow (by positivity),
    log_div hy.ne' hx.ne',log_div one_ne_zero (by positivity),log_one,log_rpow h]
  push_cast
  linarith only [hz]

theorem absorb (C P : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, C*(1/(T t)^(P+1)) ≤ 1/(T t)^P := by
  filter_upwards [CutoffRange.eventually,T_atTop.eventually_ge_atTop C] with t h hc
  have hp := h.pos
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
  rw [rpow_add hp,rpow_one]
  field_simp
  ring

end
end IsingLattice.Temperature
