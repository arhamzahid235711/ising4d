import Ising4D.formal.NarrowDecay

/-!
# Comparison and path costs at fixed offsets

The same annular comparison handles both orientations of every
retained leg. The threshold is 4^8/T^8 on the weighted two-point
function, including marks much farther than the gap cutoff.
-/

namespace IsingLattice.Narrow

noncomputable section

open Filter Real Thermal PalmEstimate Grid
open scoped Topology

variable {t a b c d f x y z : ℝ} {ε : ℝ → ℝ}

theorem Poly.crossing (ha : 0 < a) :
    Poly (fun t => crossingLog (radius a t)) := by
  apply (Poly.clock.pow 8).bound
  filter_upwards [radius_bounds ha,CutoffRange.eventually] with t h ht
  have h₁ : (2:ℝ) ≤ radius a t := by exact_mod_cast h.1
  have h₂ : (radius a t:ℝ)+2 ≤ 2*(radius a t:ℝ) := by linarith
  have h₃ := log_le_log (by positivity) h₂
  rw [log_mul (by norm_num) (by linarith)] at h₃
  refine ⟨(crossingLog_pos _).le,?_⟩
  apply pow_le_pow_left₀ (log_nonneg (by linarith : (1:ℝ) ≤ radius a t + (2:ℝ)))
  linarith only [h₃,h.2.2.2.2.1,ht.2.2.1,log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

theorem Rapid.path (ha : 0 < a) (hab : a < b) :
    Rapid (fun t => pathProfile (radius b t) (radius a t)) :=
  ((Poly.crossing ha).pow 2).mul_rapid (Rapid.radius_ratio ha hab).sqrt

theorem Rapid.gap (ha : 0 < a) (hab : a < b) :
    Rapid (fun t => gapError 2 irCost (radius b t) (radius a t)) := by
  let K := neutralFactor 2 irCost
  have hp : 0 ≤ K := neutralFactor_nonneg (by norm_num) irCost_pos.le
  have h := (Poly.const hp).mul_rapid ((((Rapid.radius_ratio ha hab).square).mul
    (Poly.crossing (ha.trans hab))).mul (Poly.crossing ha))
  refine h.bound (Eventually.of_forall fun t => ?_)
  unfold gapError
  have h₁ := crossingLog_pos (radius a t)
  have h₂ := crossingLog_pos (radius b t)
  exact ⟨mul_nonneg hp (by positivity),le_of_eq (by rw [div_pow]; unfold K; ring)⟩

theorem Rapid.exchange (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    Rapid (fun t => exchangeBound 2 irCost (radius c t) (radius b t) (radius a t)) := by
  apply (Rapid.gap (ha.trans hab) hbc).add
  have hp : 0 ≤ windowFactor 2 * (144*irCost*1) := by
    have := windowFactor_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    have := irCost_pos
    positivity
  apply ((Poly.const hp).mul_rapid
    ((Rapid.radius_ratio ha hab).square.mul (Poly.crossing (ha.trans hab)))).bound
  filter_upwards [radius_bounds ha] with t h
  have h₁ := crossingLog_pos (radius b t)
  have h₂ : 0 < (radius a t:ℝ) := by exact_mod_cast show 0 < radius a t by have := h.1; omega
  refine ⟨by positivity,?_⟩
  apply (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h₂)
    (pow_le_pow_left₀ h₂.le (le_add_of_nonneg_left zero_le_one) 2)).trans_eq
  rw [div_pow]
  ring

theorem Rapid.price (ha : 0 < a) (hab : a < b) (hbc : b < c) (hd : 0 < d)
    (hdf : d < f) (he : Rapid ε) :
    Rapid (fun t => priceError 2 irCost (ε t)
      (radius c t) (radius b t) (radius f t) (radius d t) (radius a t)) := by
  have h₁ := Rapid.gap (ha.trans hab) hbc
  have h₂ := Rapid.gap hd hdf
  have hx := (Poly.const (show (0:ℝ) ≤ 2 by norm_num)).mul_rapid
    (Rapid.exchange ha hab hbc)
  exact (((he.add he).add (h₁.add h₂)).add (hx.add (he.add h₂))).add
    (((he.add he).add h₂).add (he.add h₂))

theorem Rapid.mesh (ha : 0 < a) (hab : a < b) :
    Rapid (fun t => logPrice (radius b t) (radius a t)) := by
  have hd : 0 < (b-a)/2 := half_pos (sub_pos.mpr hab)
  have hk := decayRate_pos
  apply (Rapid.exp
    (show 0 < decayRate*((b-a)/2)^((1:ℝ)/4) by positivity)
    (show (0:ℝ)<1/400 by norm_num)).bound
  filter_upwards [radius_gap ha hab,CutoffRange.eventually] with t h ht
  refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (neg_le_neg ?_)⟩
  rw [mul_assoc,show (1:ℝ)/400 = (1/100)*(1/4) by norm_num,rpow_mul ht.pos.le,
    ← mul_rpow hd.le (rpow_nonneg ht.pos.le _)]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (mul_nonneg hd.le (rpow_nonneg ht.pos.le _)) h (by norm_num)) hk.le

def threshold (t : ℝ) := (4:ℝ)^8 / T t ^ 8

theorem threshold_pos (ht : 0 < T t) : 0 < threshold t := by
  unfold threshold
  positivity

theorem pins (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, PinFamily (betaC-t) (radius b t) (radius a t)
      (logPrice (radius b t) (radius a t)) (threshold t) := by
  have hd := half_pos (sub_pos.mpr hab)
  obtain ⟨J,hJ⟩ := pin_family (A := ((b-a)/2)⁻¹) (inv_pos.mpr hd)
    (show (0:ℝ)<1/100 by norm_num) zero_lt_one (Nat.cast_nonneg (α:=ℝ) 8)
  filter_upwards [radius_bounds ha,radius_bounds (ha.trans hab),CutoffRange.eventually,
    (radius_log_top ha).eventually_ge_atTop J,radius_order ha hab 2,radius_gap ha hab,
    grid_cutoff,eventually_lt_nhds (half_pos critical_point_bounds.1) |>.filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with t h k ht hj ho hg hc ht'
  have hp := ht.pos
  have hr := k.1
  apply hJ ht.1 ht'.le (hc.restrict ht.1.le h.2.2.2.2.2) (by omega) (by omega) hj _
    (threshold_pos hp).le
  · have hl := h.2.2.2.1.trans (log_le_log
      (by exact_mod_cast show 0 < radius a t by have := h.1; omega)
      (le_add_of_nonneg_left (show 0 ≤ (2:ℝ) by norm_num)))
    rw [threshold,rpow_natCast,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
      one_mul,← mul_pow]
    exact pow_le_pow_left₀ hp.le (by linarith only [hl]) 8
  · apply (rpow_le_rpow (by linarith only [h.2.2.2.1,hp] : 0 ≤ log (radius a t))
      (show log (radius a t) ≤ T t by linarith only [h.2.2.2.2.1,hp]) (by norm_num : (0:ℝ)≤1/100)).trans
    rw [le_inv_mul_iff₀ hd]
    exact hg

end
end IsingLattice.Narrow
