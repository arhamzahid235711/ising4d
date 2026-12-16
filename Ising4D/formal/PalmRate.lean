import Ising4D.formal.PalmBubbleTail

/-!
# A power budget in the actual visit clock

Converting log(T)/T to an arbitrarily small power loss uses only
the coarse upper bound on the clock. Its divergence is a separate
statement, isolated here under the DP13 input.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}

def upperCost : ℝ := max 1 (12*bubbleBudget irCost)

def tailCost (ε : ℝ) := 2 + 4*farCost + 1648*relativeCost*upperCost/ε

theorem upperCost_ge : 1 ≤ upperCost := le_max_left _ _

theorem tailCost_ge (hε : 0 < ε) : 2 ≤ tailCost ε := by
  have hf := farCost_pos
  have hc := relativeCost_nonneg
  have hu := zero_le_one.trans upperCost_ge
  unfold tailCost
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 4*farCost)).trans
    (le_add_of_nonneg_right (by positivity))

theorem mass_upper : ∀ᶠ t in 𝓝[>] 0, outerMass t ≤ upperCost*T t := by
  filter_upwards [CutoffRange.eventually,coarse_upper Sliding.infrared] with t h hu
  have hc : 12*bubbleBudget irCost ≤ upperCost := le_max_right _ _
  have hv : B t ≤ 3*bubbleBudget irCost*T t := hu.2.1
  linarith only [h.clock_bounds.2.2.2,hv,mul_le_mul_of_nonneg_right hc h.pos.le]

theorem absorb_log {x W : ℝ} (ha : 0 < a) (hx : 0 < x) (hw : 1 ≤ W)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hu : a ≤ W*x) :
    a*(log x/x) ≤ (W/ε)*a^ε := by
  have hp := rpow_le_rpow ha.le hu (sub_nonneg.mpr hε')
  rw [mul_rpow (zero_le_one.trans hw) hx.le] at hp
  have h₁ := hp.trans (mul_le_mul_of_nonneg_right
    (rpow_le_self_of_one_le hw (show 1-ε ≤ 1 by linarith)) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (rpow_pos_of_pos ha ε).le
  rw [← rpow_add ha,sub_add_cancel,rpow_one] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ (rpow_pos_of_pos hx ε).le
  rw [mul_right_comm (W*x^(1-ε)),mul_assoc W,← rpow_add hx,sub_add_cancel,rpow_one] at h₃
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (log_le_rpow_div hx.le hε) hx.le) ha.le).trans ?_
  rw [div_right_comm,← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hx).mpr (by linarith only [h₃])) hε.le

theorem power_loss (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ t in 𝓝[>] 0, 4*spinLoss t ≤ (tailCost ε)*(outerMass t)^ε := by
  filter_upwards [CutoffRange.eventually,split_loss,mass_upper] with t h hs hu
  obtain ⟨h₁,_,ha,_⟩ := h.clock_bounds
  have hb := h₁.trans ha
  have hp := h.pos
  have hf := farCost_pos
  have hc := relativeCost_nonneg
  have hj : 0 ≤ log (T t)/T t := div_nonneg (zero_le_one.trans h.2.2.2.1) hp.le
  have hnear := (mul_le_mul_of_nonneg_right ha hj).trans
    (absorb_log (zero_lt_one.trans_le hb) hp upperCost_ge hε hε' hu)
  have ht : 1 ≤ T t := by linarith only [h.2.2.1]
  have hfar := (div_le_self hf.le (one_le_pow₀ ht : 1 ≤ (T t)^3)).trans
    (le_mul_of_one_le_right hf.le (one_le_rpow hb hε.le))
  have hx := mul_le_mul_of_nonneg_left hnear hc
  have hz := rpow_pos_of_pos (zero_lt_one.trans_le hb) ε
  unfold tailCost
  simp only [div_eq_mul_inv] at hs hx hfar ⊢
  linarith only [hs,hx,hfar,hz]

theorem reciprocal_inputs (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ t in 𝓝[>] 0, 4*spinLoss t ≤ outerMass t ∧
      4*spinLoss t/outerMass t ≤ tailCost ε*(outerMass t)^(-1+ε) ∧
      B t ≤ 2*outerMass t := by
  filter_upwards [CutoffRange.eventually,small_loss,power_loss hε hε'] with t h hx hy
  obtain ⟨h₁,_,ha,_⟩ := h.clock_bounds
  have hp := zero_lt_one.trans_le (h₁.trans ha)
  refine ⟨hx.trans ha,?_,?_⟩
  · rw [show -1+ε = ε-1 by ring,rpow_sub hp,rpow_one,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hy hp.le
  · unfold spinLoss at hx
    linarith only [hx,ha,h₁]

theorem CutoffRange.no_exit (h : CutoffRange t) (ht : 3856*irCost*16 < T t) :
    ¬ AtSharpScale (betaC-t) (4*rho t) := by
  apply short_radius_no_exit Sliding.infrared h.1 h.2.1
  have hc := irCost_pos
  have he := mul_le_mul_of_nonneg_left h.near (by positivity : 0 ≤ 3856*irCost*16)
  rw [← mul_div_assoc,mul_one] at he
  have hv := he.trans_lt ((div_lt_one h.pos).mpr ht)
  change 3856*irCost*(↑(4*rho t):ℝ)^2*t < 1
  push_cast
  linarith only [hv]

theorem loglog_clock {n₀ : ℕ} {b : ℝ} (hd : DP13 n₀ b) (h₀ : 1 ≤ n₀) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, log (log (rho t)) ≤ K*outerSpin t := by
  have hβ := critical_point_bounds.1
  have hp : 0 < b/(1283*betaC) := by positivity
  refine ⟨_,logBubbleConstant_pos (hardyConstant_pos hp (initialAxis_pos n₀)),?_⟩
  filter_upwards [CutoffRange.eventually,near_critical_interval,
    T_atTop.eventually (eventually_gt_atTop (3856*irCost*16)),
    rho_log_top.eventually (eventually_gt_atTop (log 3))] with t h hc ht hr
  have hl : 3 ≤ rho t := by
    by_contra! h'
    have hx := log_le_log (show (0:ℝ)<rho t by
      exact_mod_cast show 0 < rho t by have := h.logs; omega)
      (show (rho t:ℝ) ≤ 3 by exact_mod_cast h'.le)
    exact not_le.mpr hr hx
  exact spin_loglog near_axial hp (hd.axial h₀ near_upper) hc hl (h.no_exit ht)

theorem clock_divergence {n₀ : ℕ} {b : ℝ} (hd : DP13 n₀ b) (h₀ : 1 ≤ n₀) (hb : 0 < b) :
    Tendsto outerSpin (𝓝[>] 0) atTop ∧ Tendsto outerMass (𝓝[>] 0) atTop := by
  obtain ⟨K,hK,h⟩ := loglog_clock hd h₀ hb
  have hs : Tendsto outerSpin (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [h,(tendsto_log_atTop.comp rho_log_top).eventually_ge_atTop (K*y)]
      with t ht hu
    exact (mul_le_mul_left hK).mp (hu.trans ht)
  exact ⟨hs,tendsto_atTop_mono' _ (CutoffRange.eventually.mono
    (fun _ h => h.clock_bounds.2.2.1)) hs⟩

end
end IsingLattice.PalmEstimate
