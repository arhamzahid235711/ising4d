import Ising4D.formal.PalmCutoff

/-!
# Ordinary spin tail beyond the geometric observation range

The infrared tail is used only beyond the enlarged radius. The
intermediate annulus uses the relative sliding estimate. These two
errors use no estimate on q beyond the coarse susceptibility bound.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}

def irCost := pointCost Sliding.constant

def relativeCost := slideCost Sliding.constant

def outerSpin (t : ℝ) := bubble (G (betaC-t)) (rho t)

def outerMass (t : ℝ) := mass (betaC-t) (rho t)

def spinLoss (t : ℝ) := B t - outerSpin t

def farCost : ℝ := 32*irCost*bubbleBudget irCost

def relativeLoss (t : ℝ) := farCost/(T t)^3 + 412*relativeCost*(log (T t)/T t)

theorem irCost_pos : 0 < irCost :=
  zero_lt_one.trans_le (Sliding.infrared.one_le critical_point_bounds.1.le)

theorem relativeCost_nonneg : 0 ≤ relativeCost := slideCost_nonneg _

theorem farCost_pos : 0 < farCost :=
  mul_pos (mul_pos (by norm_num) irCost_pos) (coarse_budget Sliding.infrared)

theorem CutoffRange.clock_bounds (h : CutoffRange t) :
    1 ≤ outerSpin t ∧ outerSpin t ≤ B t ∧ outerSpin t ≤ outerMass t ∧
    outerMass t ≤ 4*B t := by
  obtain ⟨hβ,_,hG⟩ := h.subcritical
  refine ⟨bubble_one _ (G_zero hβ) _,?_,bubble_le_clock hβ hG _,
    (clock_upper hβ hG _).trans (fullClock_bounds hβ hG).2⟩
  exact (G_sq_summable hβ hG).sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem CutoffRange.far_tail (h : CutoffRange t)
    (hχ : t*chi (betaC-t) ≤ 8*bubbleBudget irCost*T t) :
    B t - bubble (G (betaC-t)) (farRadius t) ≤ farCost/(T t)^3 := by
  let V := farRadius t
  obtain ⟨hβ,hc,hG⟩ := h.subcritical
  let e := B t - bubble (G (betaC-t)) V
  have hn : 0 ≤ e :=
    sub_nonneg.mpr ((G_sq_summable hβ hG).sum_le_tsum _ (fun _ _ => sq_nonneg _))
  have hp := h.pos
  have ht := h.1
  have hs : (V:ℝ)^2*e ≤ irCost*chi (betaC-t) :=
    (Sliding.infrared_at hβ hc).tail hβ hG V
  have hw : (T t)^4 ≤ 4*(V:ℝ)^2*t := h.far
  change e ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_right hp).mp
  unfold farCost
  linarith only [mul_le_mul_of_nonneg_right hw hn,mul_le_mul_of_nonneg_right hs ht.le,
    mul_le_mul_of_nonneg_left hχ irCost_pos.le]

theorem CutoffRange.between (h : CutoffRange t) :
    bubble (G (betaC-t)) (farRadius t) - outerSpin t ≤
      412*relativeCost*outerSpin t*(log (T t)/T t) := by
  obtain ⟨hl,hr,hu,hv⟩ := h.logs
  obtain ⟨hβ,hc,_⟩ := h.subcritical
  let e := bubble (G (betaC-t)) (farRadius t) - outerSpin t
  have hn : 0 ≤ e :=
    sub_nonneg.mpr (bubble_mono (G (betaC-t)) (show rho t ≤ farRadius t by omega))
  have hs : e*log (rho t) ≤ relativeCost*outerSpin t*(log (farRadius t)-log (rho t)) :=
    Sliding.slide hβ hc hl hr
  have hp := zero_le_one.trans h.clock_bounds.1
  change e ≤ _
  rw [← mul_div_assoc,le_div_iff₀ h.pos]
  have ht := ((mul_le_mul_of_nonneg_left hu hn).trans hs).trans
    (mul_le_mul_of_nonneg_left hv (mul_nonneg relativeCost_nonneg hp))
  calc
    e*T t = 4*(e*(T t/4)) := by ring
    _ ≤ 4*(relativeCost*outerSpin t*(103*log (T t))) :=
      mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = _ := by ring

theorem split_loss :
    ∀ᶠ t in 𝓝[>] 0, spinLoss t ≤ farCost/(T t)^3 +
      412*relativeCost*outerSpin t*(log (T t)/T t) := by
  filter_upwards [CutoffRange.eventually,coarse_upper Sliding.infrared] with t h hc
  unfold spinLoss
  linarith only [h.far_tail hc.1,h.between]

theorem relativeLoss_zero : Tendsto relativeLoss (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp T_atTop
  have hu := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp T_atTop
  simpa only [relativeLoss,Function.comp_def,id_eq,mul_zero,add_zero] using
    (ht.const_div_atTop farCost).add (hu.const_mul (412*relativeCost))

theorem relative_loss :
    ∀ᶠ t in 𝓝[>] 0, spinLoss t ≤ relativeLoss t * outerSpin t := by
  filter_upwards [CutoffRange.eventually,split_loss] with t h hs
  have ht := h.pos
  have hx := farCost_pos
  have hu := le_mul_of_one_le_right (by positivity : 0 ≤ farCost/(T t)^3) h.clock_bounds.1
  unfold relativeLoss
  linarith only [hs,hu]

/-- The small relative tail does not require divergence of the bubble. -/
theorem small_loss :
    ∀ᶠ t in 𝓝[>] 0, 4*spinLoss t ≤ outerSpin t := by
  filter_upwards [CutoffRange.eventually,relative_loss,
    relativeLoss_zero.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with t h hs hx
  linarith only [hs,mul_le_mul_of_nonneg_right hx.le (zero_le_one.trans h.clock_bounds.1)]

theorem outerSpin_ratio : Tendsto (fun t => outerSpin t / B t) (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto (fun t => 1-relativeLoss t) (𝓝[>] 0) (𝓝 1) := by
    simpa using relativeLoss_zero.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds ?_ ?_
  · filter_upwards [CutoffRange.eventually,relative_loss] with t h he
    obtain ⟨h₁,h₂,_⟩ := h.clock_bounds
    have hp := zero_lt_one.trans_le (h₁.trans h₂)
    have hr : 0 ≤ relativeLoss t := by
      by_contra! hn
      exact (not_lt_of_ge h₂) (by
        unfold spinLoss at he
        linarith only [he,mul_neg_of_neg_of_pos hn (zero_lt_one.trans_le h₁)])
    rw [le_div_iff₀ hp]
    unfold spinLoss at he
    linarith only [he,mul_le_mul_of_nonneg_left h₂ hr]
  · filter_upwards [CutoffRange.eventually] with t h
    obtain ⟨h₁,h₂,_⟩ := h.clock_bounds
    exact (div_le_one (zero_lt_one.trans_le (h₁.trans h₂))).mpr h₂

end
end IsingLattice.PalmEstimate
