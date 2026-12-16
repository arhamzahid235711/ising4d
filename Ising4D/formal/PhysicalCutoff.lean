import Ising4D.formal.PhysicalWindow
import Ising4D.formal.TemperatureSpin
import Ising4D.formal.NarrowBubble

/-!
# A uniform cutoff before the two-temperature comparison

At every fixed positive offset the new temperature's inner spin
bubble differs from the old full bubble by at most √B. The sign in
which heating would cost a lost tail is supplied by the sliding
estimate. In the other sign the pointwise critical comparison and
a box sum are enough. No bubble slope or quartic estimate is needed.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Real Narrow PalmEstimate Finset
open scoped Topology

variable {t s k : ℝ} {r : ℕ}

def shiftCost := 48*bubbleBudget irCost * (81*irCost) * 2

theorem inner_shift (h : CutoffRange t) (hr : 1 ≤ r) (hu : r ≤ rho t)
    (he : ∀ x : Site, 0 ≤ G betaC x - G (betaC-t) x ∧
      G betaC x - G (betaC-t) x ≤ 24*bubbleBudget irCost*(t*(1+T t))) :
    bubble (G betaC) r - bubble (G (betaC-t)) r ≤ shiftCost := by
  have hβ := critical_point_bounds.1.le
  have hi := irCost_pos
  have hc := bubbleBudget_pos hi.le
  have ht := h.pos
  have ht' := h.1
  have hR : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hs : ∑ x ∈ box r, G betaC x ≤ 81*irCost*(r:ℝ)^2 := by
    refine (infrared_box hβ Sliding.infrared r).trans ?_
    rw [mul_comm 81,mul_assoc irCost 81]
    apply mul_le_mul_of_nonneg_left _ hi.le
    nlinarith only [hR]
  have hw : (r:ℝ)^2*t*(1+T t) ≤ 2 := by
    have hm := (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_le.mpr hu) 2) ht'.le).trans h.near
    apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans
    rw [one_div,inv_mul_le_iff₀ ht]
    linarith only [h.2.2.1]
  unfold bubble
  rw [← sum_sub_distrib]
  have h₁ : ∀ x, G betaC x ^ 2 - G (betaC-t) x ^ 2 ≤
      48*bubbleBudget irCost*(t*(1+T t)) * G betaC x := by
    intro x
    have h₂ := mul_le_mul_of_nonneg_right (he x).2 (G_nonneg hβ x)
    linarith only [h₂,sq_nonneg (G betaC x - G (betaC-t) x)]
  refine (sum_le_sum (s := box r) (fun x _ => h₁ x)).trans ?_
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 48*bubbleBudget irCost*(81*irCost)))

theorem inner_mono {β γ : ℝ} (hβ : 0 ≤ β) (hl : β ≤ γ) (r : ℕ) :
    bubble (G β) r ≤ bubble (G γ) r :=
  sum_le_sum fun x _ => pow_le_pow_left₀ (G_nonneg hβ _) (G_mono hβ hl x) 2

theorem relative_sqrt (a : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, a * B t * relative t ≤ √(B t) := by
  filter_upwards [relative_square a,CutoffRange.eventually] with t he ht
  have hp := zero_le_one.trans (ht.clock_bounds.1.trans ht.clock_bounds.2.1)
  apply le_sqrt_of_sq_le
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right he hp).trans_eq (one_mul _))

theorem cutoff_all (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, 0 < s → s ≤ t →
      |bubble (G (betaC-s)) (radius k t) - B t| ≤ √(B t) := by
  filter_upwards [CutoffRange.eventually,radius_bounds hk,Narrow.shell_bound hk,
    relative_sqrt (shellCost k),temperature_spin Sliding.infrared,
    bubble_atTop.eventually_ge_atTop (shiftCost^2)]
      with t ht hr hl he hh hB s hs hst
  have hw := inner_shift ht (by have := hr.1; omega : 1 ≤ radius k t) hr.2.2.2.2.2 hh
  have hb : bubble (G (betaC-t)) (radius k t) ≤ B t :=
    (G_sq_summable ht.subcritical.1 ht.subcritical.2.2).sum_le_tsum _ fun _ _ => sq_nonneg _
  have h₁ := inner_mono ht.subcritical.1 (sub_le_sub_left hst betaC) (radius k t)
  have h₂ := inner_mono (sub_nonneg.mpr (hst.trans ht.2.1.le))
    (sub_le_self betaC hs.le) (radius k t)
  rw [abs_le]
  constructor
  · linarith only [h₁,hl,he]
  · linarith only [h₂,hb,hw,le_sqrt_of_sq_le hB]

theorem cutoff (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      |bubble (G (betaC-s)) (radius k t) - B t| ≤ √(B t) := by
  filter_upwards [cutoff_all hk] with t h s hs
  exact h s hs.1 hs.2.1

theorem volume :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → chi (betaC-s) ≤ t^((-7:ℝ)/4) := by
  let c := 12*bubbleBudget irCost
  have hc : 0 < c := mul_pos (by norm_num) (bubbleBudget_pos irCost_pos.le)
  filter_upwards [CutoffRange.eventually,eventually_prefix (coarse_upper Sliding.infrared),
    T_atTop.eventually_ge_atTop (8*log c)] with t ht hu hl s hs
  have hp := ht.pos
  have h : s*chi (betaC-s) ≤ 8*bubbleBudget irCost*T s := (hu s ⟨hs.1,hs.2.1⟩).1
  have h₁ : chi (betaC-s) ≤ c*T t / s := by
    rw [le_div_iff₀ hs.1, mul_comm _ s]
    have h₂ := mul_le_mul_of_nonneg_left hs.2.2
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (bubbleBudget_pos irCost_pos.le).le)
    unfold c
    linarith only [h,h₂]
  apply h₁.trans
  have hx : log t = -T t := by simp [T]
  have hy : log s = -T s := by simp [T]
  have ht' := ht.1
  have hs' := hs.1
  rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) hs'.ne',
    log_mul hc.ne' hp.ne',log_rpow ht',hx,hy]
  linarith only [hl,ht.2.2.2.2,ht.2.2.2.1,hs.2.2]

end
end IsingLattice.Thermal.Physical
