import Ising4D.formal.PinVisitNoise
import Ising4D.formal.PinWindowFamily
import Ising4D.formal.PinInverse

/-!
# Paying the pinned visit error uniformly in the physical window

The observation radius has logarithm T/20, and both fixed endpoints
are required to be at least R405 away from the observation root.
Even a threshold T⁻⁸⁰ leaves a rapidly decreasing peel error.
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

def pinSlack (t : ℝ) := 1/(T t)^80
def pinMesh (t : ℝ) := logPrice (radius 420 t) (radius 410 t)
def pinRadius (t : ℝ) := shortRadius 20 t
def pinWidth (t : ℝ) := radius 405 t

theorem pin_ratio : Rapid (fun t => (pinRadius t:ℝ)^2 / pinWidth t) := by
  apply (Rapid.exp (by norm_num : (0:ℝ)<1/10) zero_lt_one).bound
  filter_upwards [short_bounds (by norm_num : (0:ℝ)<20),radius_bounds (by norm_num : (0:ℝ)<405),
    CutoffRange.eventually] with t h k ht
  have hm : 0 < (pinRadius t:ℝ) := by exact_mod_cast
    (show 0 < pinRadius t by unfold pinRadius; have := h.1; omega)
  have hR : 0 < (pinWidth t:ℝ) := by exact_mod_cast
    (show 0 < pinWidth t by unfold pinWidth; have := k.1; omega)
  refine ⟨by positivity,?_⟩
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_div (by positivity) hR.ne',
    log_pow,log_exp,rpow_one]
  push_cast
  unfold pinRadius pinWidth
  linarith only [ht.pos,h.2.2,k.2.2.2.1]

def pinMajor (t : ℝ) :=
  8*noisePoint*noiseStar * (((pinRadius t:ℝ)^2/pinWidth t)^2) *
    (crossingLog (pinRadius t))^2 * (T t)^8 * (T t)^80

theorem pin_rapid : Rapid pinMajor := by
  have h₁ := Poly.const (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
    noisePoint_nonneg) noiseStar_nonneg)
  have h₂ := (Poly.short_crossing (by norm_num : (2:ℝ)≤20)).pow 2
  exact ((((h₁.mul_rapid pin_ratio.square).mul h₂).mul (Poly.clock.pow 8)).mul
    (Poly.clock.pow 80))

theorem pin_threshold_inv (h : Window t s) (ht : 0 < T t) :
    (threshold s)⁻¹ ≤ (T t)^8 := by
  have hs := ht.trans_le (T_antitone h.1 h.2.1)
  rw [threshold,inv_div,← div_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h.2.2,ht]) _

theorem pin_factor : ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    pinPeelBudget (pinRadius t) (pinWidth t) (threshold s) (pinSlack t) ≤ 1/B t := by
  filter_upwards [price_time,pin_rapid 2] with t hp hr s hs
  have h := hp s hs
  have h₁ := (mul_le_mul_of_nonneg_left (h.mono.trans h.clock) hr.1).trans hr.2
  refine le_trans ?_ ((le_div_iff₀ (zero_lt_one.trans_le h.large)).mpr h₁)
  have h₂ := pin_threshold_inv hs h.valid.pos
  have := noisePoint_nonneg; have := noiseStar_nonneg
  unfold pinPeelBudget pinSlack pinMajor
  rw [one_div,inv_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity))
    (by positivity)

theorem pin_mesh : ∀ᶠ t in 𝓝[>] 0, 0 < pinMesh t ∧ pinMesh t ≤ 1/B t := by
  have he : Rapid pinMesh :=
    Rapid.mesh (by norm_num : (0:ℝ)<410) (by norm_num : (410:ℝ)<420)
  filter_upwards [(he.mul Poly.bubble) 0,bubble_atTop.eventually_ge_atTop 1] with t h hb
  refine ⟨exp_pos _,(le_div_iff₀ (zero_lt_one.trans_le hb)).mpr ?_⟩
  simpa only [pow_zero,mul_one] using h.2

structure PinVisitScale (t : ℝ) : Prop where
  test : pinRadius t ≤ radius 420 t
  point : radius 410 t ≤ pinWidth t
  cut : pinWidth t ≤ radius 385 t
  room : 4 * pinRadius t ≤ pinWidth t
  ready : CrossingReady betaC 2 (pinRadius t)

theorem pin_visit_scale : ∀ᶠ t in 𝓝[>] 0, PinVisitScale t := by
  obtain ⟨_,he⟩ := sharp_envelope_lattice
  filter_upwards [short_order_radius (by norm_num : (5:ℝ)≤20) (by norm_num : (0:ℝ)<420) 1,
    Temperature.radius_lt (by norm_num : (0:ℝ)<405) (by norm_num : (405:ℝ)<410),
    Temperature.radius_lt (by norm_num : (0:ℝ)<385) (by norm_num : (385:ℝ)<405),
    short_order_radius (by norm_num : (5:ℝ)≤20) (by norm_num : (0:ℝ)<405) 4,
    (short_top (by norm_num : (0:ℝ)<20)).eventually (eventually_crossingReady he)]
    with t h₁ h₂ h₃ h₄ h₅
  rw [one_mul] at h₁
  exact ⟨h₁,h₂.le,h₃.le,h₄,h₅⟩

end
end IsingLattice.Thermal.Physical
