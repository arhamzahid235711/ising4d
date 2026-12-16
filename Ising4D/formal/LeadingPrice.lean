import Ising4D.formal.LeadingSupport
import Ising4D.formal.MarkLimit

/-!
# Joint retained mark cost on a generating pin

The covariance input is required for a single bounded exterior
score. Its application to the unbounded leading sum is by truncation,
using the pinned second moment in pin_trim. Only after this step do
we multiply the retained marginal cost by the earlier local price.
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

open IsingCurrent Ordered Finset Price

private theorem leading_gap :
    ∀ᶠ t in 𝓝[>] 0, radius 390 t + rounded (T t/20) ≤ radius 385 t := by
  filter_upwards [radius_bounds (show (0:ℝ)<390 by norm_num),
    radius_order (show (0:ℝ)<385 by norm_num) (show (385:ℝ)<390 by norm_num) 2,
    T_atTop.eventually_ge_atTop 1] with t hr ho ht
  have hp : 0 < (radius 390 t : ℝ) := by exact_mod_cast (show 0 < radius 390 t by have := hr.1; omega)
  have hm : rounded (T t/20) ≤ radius 390 t := by
    have hm' : (rounded (T t/20) : ℝ) ≤ radius 390 t := by
      refine (Nat.floor_le (exp_pos _).le).trans ?_
      rw [← exp_log hp,exp_le_exp]
      linarith only [hr.2.2.2.1,ht]
    exact_mod_cast hm'
  omega

private theorem leading_pay {d b j p r w k : ℝ}
    (hb : 1 ≤ b) (hw : 0 ≤ w) (hr : w+2 ≤ r) (hj : 0 ≤ j)
    (hp : p ≤ w/b+1/b) (he : j ≤ k/b*d + 1/r^9) :
    p*j+1/r^48 ≤ ((w+1)*k)/b^2*d + 1/r^8 := by
  have hr₀ : 1 ≤ r := by linarith
  have hr' : 0 < r := by linarith
  have hb' : 0 < b := by linarith
  have hp' : (w+1)/b ≤ w+1 := div_le_self (by linarith) hb
  have hu : 1/r^48 ≤ 1/r^9 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr₀ (by decide))
  rw [← add_div] at hp
  calc
    _ ≤ (w+1)/b * (k/b*d + 1/r^9) + 1/r^9 :=
      add_le_add (mul_le_mul hp he hj (by positivity)) hu
    _ = ((w+1)*k)/b^2*d + ((w+1)/b + 1)/r^9 := by ring
    _ ≤ ((w+1)*k)/b^2*d + r/r^9 :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by congr 1; field_simp; ring

theorem leading_price {W : ℝ} (hW : 0 ≤ W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    w (betaC-s) (radius 430 t) (radius 425 t) ≤ W/B t →
    ∀ᶠ S : Finset Site in atTop, ∀ z a b : S, z.val = 0 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) b.val →
      radius 350 t ≤ maxRadius (a.val-b.val) →
      Shifted.BoundCovariance t s z a →
      ∀ V : Finset S, (∀ v ∈ V, radius 385 t < maxRadius v.val ∧
        eligible (betaC-s) (1/T t^80) (radius 405 t) (farRadius s ^ 2) v.val ∧
        v.val-a.val ∉ box (radius 405 t)) →
      let β := betaC-s
      let m := rounded (T t/20)
      integral (pinVisit β z a) (fun P =>
        localMark β S z (radius 430 t) (radius 425 t) P *
        Removal.leading β b.val m V P) ≤
      K/(B t)^2 * dualTail β a.val b.val (radius 400 t) + 1/T t^8 := by
  obtain ⟨k,hk,h⟩ := retained_price
  refine ⟨(W+1)*k,by positivity,?_⟩
  filter_upwards [h,Shifted.scale,price_time,leading_gap,T_atTop.eventually_ge_atTop (W+2)]
    with t he hsc ht hg hr s hs hw
  have h₁ := hsc s hs
  have hβ := h₁.cut.subcritical.1
  have hsum := h₁.cut.subcritical.2.2
  have hb := (ht s hs).large
  filter_upwards [he s hs,markPrice_eventually hβ hsum (radius 430 t) (radius 425 t) {0}
    (show 0 < 1/B t from one_div_pos.mpr (by linarith))] with S hl hp z a b hz ha hy hab hc V hv
  let F := Removal.leading (betaC-s) b.val (rounded (T t/20)) V
  have hf (P : Set S) : 0 ≤ F P :=
    Removal.leading_nonneg hβ hsum _ _ _ P
  refine (Shifted.pin_trim h₁ hz ha hy hc F (fun P =>
    ⟨hf P,Removal.leading_le hβ hsum _ _ _ P⟩)
    (Removal.leading_congr _ _ V hg (fun v hv' => (hv v hv').1))).trans ?_
  refine leading_pay hb hW hr
    (sum_nonneg fun P _ => mul_nonneg (pinVisit_nonneg hβ hsum z a P) (hf P)) ?_
    (hl z a b hz ha hy hab V hv)
  have hu := (abs_le.mp (hp z (by simp [hz]))).2
  linarith only [hu,hw]

end
end IsingLattice.Thermal.Physical
