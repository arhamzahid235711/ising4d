import Ising4D.formal.RateTime
import Ising4D.formal.PriceMatching

/-!
# Moving a narrow contact price to a second temperature

The integer radii and the target interaction are fixed at deficit t.
Only the law of the sampled contact is moved to deficit s. The error
is small compared with both 1/B(t) and relative(t)/B(t).
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

theorem PriceTime.w_small (h : PriceTime t s) (hw : 1 ≤ width t) :
    1/T t^(3:ℝ) ≤ 1/B t ∧ 1/T t^(3:ℝ) ≤ relative t / B t := by
  have hp := h.valid.pos
  have hb := zero_lt_one.trans_le h.large
  have h₁ := h.mono.trans h.clock
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
  refine ⟨one_div_le_one_div_of_le hb (h₁.trans (pow_le_pow_right₀ h.one (by decide))),?_⟩
  rw [relative,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,
    mul_le_mul_of_nonneg_right hw (pow_nonneg hp.le 3)]

theorem window_w_change (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    let e := |w (betaC-s) (radius b t) (radius a t) - w (betaC-t) (radius b t) (radius a t)|
    e ≤ 1/B t ∧ e ≤ relative t/B t := by
  filter_upwards [price_time,width_top.eventually_ge_atTop 1,
    Temperature.w_matching ha (by norm_num : (0:ℝ) ≤ 3),Temperature.radius_lt ha hab]
    with t ht hw hm hr s hs
  have he := hm s hs.1 hs.2.1 _ hr.le
  rw [abs_sub_comm] at he
  have hv := (ht s hs).w_small hw
  exact ⟨he.trans hv.1,he.trans hv.2⟩

theorem window_w (a b : ℝ) (ha : 0 < a) (hab : a < b) {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ᶠ t in 𝓝[>] 0, w (betaC-t) (radius b t) (radius a t) ≤ K / B t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      w (betaC-s) (radius b t) (radius a t) ≤ C / B t := by
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hw,window_w_change a b ha hab] with t h he s hs
  rw [add_div]
  linarith only [h,(abs_le.mp (he s hs).1).2]

theorem window_w_both (a b : ℝ) (ha : 0 < a) (hab : a < b) {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ᶠ t in 𝓝[>] 0, w (betaC-t) (radius b t) (radius a t) ≤ K / B t ∧
      |w (betaC-t) (radius b t) (radius a t) - g (betaC-t)| ≤ K*relative t/B t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      w (betaC-s) (radius b t) (radius a t) ≤ C / B t ∧
      |w (betaC-s) (radius b t) (radius a t) - g (betaC-t)| ≤ C*relative t/B t := by
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hw,window_w_change a b ha hab] with t h he s hs
  constructor
  · rw [add_div]
    linarith only [h.1,(abs_le.mp (he s hs).1).2]
  · rw [add_mul,one_mul,add_div,abs_le]
    have h₁ := abs_le.mp (he s hs).2
    have h₂ := abs_le.mp h.2
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end
end IsingLattice.Thermal.Physical
