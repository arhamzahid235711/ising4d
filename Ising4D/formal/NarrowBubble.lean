import Ising4D.formal.NarrowScale

/-!
# Last-scale ordinary bubble loss

The comparison uses the sliding spin bound up to the rounded far
radius and the coarse infrared tail beyond it. In particular no
spatial amplitude or sharp visit-clock asymptotic is an input.
-/

namespace IsingLattice.Narrow

noncomputable section

open Filter Real Thermal PalmEstimate
open scoped Topology

variable {t a b U : ℝ}

def shellCost (a : ℝ) : ℝ := farCost + 4*relativeCost*(a+2)

theorem shellCost_pos (ha : 0 < a) : 0 < shellCost a :=
  add_pos_of_pos_of_nonneg farCost_pos
    (mul_nonneg (mul_nonneg (by norm_num) relativeCost_nonneg) (by positivity))

theorem shellCost_mono : Monotone shellCost :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h le_rfl)
    (mul_nonneg (by norm_num) relativeCost_nonneg))

theorem far_log (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, log (farRadius t) - log (radius a t) ≤ (a+2)*width t := by
  filter_upwards [radius_bounds ha,CutoffRange.eventually,width_top.eventually_ge_atTop 1,
    log_small 2 (show (0:ℝ)<1/100 by norm_num)] with t h ht hw hh
  have hv : 1 ≤ T t/2+2*log (T t) := by linarith only [ht.2.2.1,ht.2.2.2.1]
  have hf : log (farRadius t) ≤ T t/2+2*log (T t) := (rounded_log hv).2.2
  change 2*log (T t) ≤ width t at hh
  linarith only [h.2.1,hf,hw,hh]

theorem shell_bound (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, B t - bubble (G (betaC-t)) (radius a t) ≤
      shellCost a * B t * relative t := by
  filter_upwards [radius_bounds ha,far_log ha,CutoffRange.eventually,
    width_top.eventually_ge_atTop 1,coarse_upper Sliding.infrared] with t h hl ht hw hu
  obtain ⟨hγ,hupper,hs⟩ := ht.subcritical
  let r := radius a t
  let F := bubble (G (betaC-t))
  have hrf : 2*r ≤ farRadius t := (Nat.mul_le_mul_left _ h.2.2.2.2.2).trans ht.logs.2.1
  have hr : F r ≤ B t := (G_sq_summable hγ hs).sum_le_tsum _ fun _ _ => sq_nonneg _
  have hp := ht.pos
  have hn : 0 ≤ F (farRadius t) - F r := sub_nonneg.mpr
    (bubble_mono _ (show r ≤ farRadius t by omega))
  have hx : (F (farRadius t) - F r) * log r ≤
      relativeCost * F r * (log (farRadius t) - log r) :=
    Sliding.slide hγ hupper h.1 hrf
  have hfr : 0 ≤ F r := zero_le_one.trans (bubble_one _ (G_zero hγ) _)
  have hx' := ((mul_le_mul_of_nonneg_left h.2.2.2.1 hn).trans hx).trans
    (mul_le_mul_of_nonneg_left hl (mul_nonneg relativeCost_nonneg hfr))
  have hy : F (farRadius t) - F r ≤ 4*relativeCost*(a+2)*B t*relative t := by
    have hf := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr relativeCost_nonneg)
      (show 0 ≤ (a+2)*width t from mul_nonneg (by positivity) (zero_le_one.trans hw))
    rw [relative,← mul_div_assoc,le_div_iff₀ hp]
    linarith only [hx'.trans hf]
  have ha₁ : 1 ≤ T t := by linarith only [ht.2.2.1]
  have hb₁ := ht.clock_bounds.1.trans ht.clock_bounds.2.1
  have hz : farCost/(T t)^3 ≤ farCost * B t * relative t := by
    have ht₃ := le_self_pow₀ ha₁ (by decide : (3:ℕ) ≠ 0)
    refine (div_le_div_of_nonneg_left farCost_pos.le hp ht₃).trans ?_
    rw [relative,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_mul_of_one_le_right farCost_pos.le hb₁).trans
      (le_mul_of_one_le_right (mul_nonneg farCost_pos.le (zero_le_one.trans hb₁)) hw)) hp.le
  unfold shellCost
  change B t - F r ≤ _
  have hm : B t - F (farRadius t) ≤ farCost * B t * relative t :=
    (ht.far_tail hu.1).trans hz
  linarith only [hy,hm]

theorem shell_half (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, B t ≤ 2 * bubble (G (betaC-t)) (radius a t) := by
  have hx : Tendsto (fun t => shellCost a * relative t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using relative_zero.const_mul (shellCost a)
  filter_upwards [shell_bound ha,hx.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    CutoffRange.eventually] with t h hc ht
  have hb := zero_le_one.trans (ht.clock_bounds.1.trans ht.clock_bounds.2.1)
  linarith only [h,mul_le_mul_of_nonneg_left hc.le hb]

theorem shell_lead (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ U) :
    ∀ᶠ t in 𝓝[>] 0, (B t - bubble (G (betaC-t)) (radius a t)) *
       (U / bubble (G (betaC-t)) (radius b t)) ≤ 2*U*shellCost a * relative t := by
  filter_upwards [shell_bound ha,shell_half hb,CutoffRange.eventually] with t h hh ht
  have hp := zero_lt_one.trans_le (bubble_one _ (G_zero ht.subcritical.1) (radius b t))
  have hw : 0 ≤ relative t := by have := ht.pos; unfold relative width; positivity
  have hs := (shellCost_pos ha).le
  rw [← mul_div_assoc,div_le_iff₀ hp]
  have hg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hs) hw
  exact (mul_le_mul_of_nonneg_right (h.trans hg) hu).trans_eq (by ring)

end
end IsingLattice.Narrow
