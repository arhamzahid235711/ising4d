import Ising4D.formal.ChainMoment
import Ising4D.formal.ManyVisit
import Ising4D.formal.CJNSplit

/-!
# All moments of a single supplemented source component

This uses the actual field coefficients on the same finite graph.
Only upper bounds on the weighted spin sums are needed. Neither
the row of a depleted terminal nor a source correlation is inverted.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ) (X : Set V) (a : V) (h : V → ℝ)
variable (P : Finset V) (w : V → ℝ)
variable {Q F C : ℝ}
variable (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z ∈ P, 0 ≤ w z) (hh : ∀ y, 0 ≤ h y)
variable (hQ : 0 ≤ Q) (hF : 0 ≤ F)
variable (hq : ∀ x ∈ insert a P, ∑ z ∈ P, w z * correlation G J (pair x z) ≤ Q)
variable (hf : ∀ z ∈ P, ∑ y, h y * correlation G J (pair z y) ≤ F)

include hJ hw hh hQ hF hq hf

/-- Markers allow arbitrary nonnegative weights on a finite set.
The one shared vacuum and the deleted-label mask are part of
markerMoment at every order. -/
theorem markerMoment_bound (p : ℕ) (hp : 1 ≤ p) :
    markerMoment G J X a h P w p ≤ chainMomentPrice p Q F := by
  obtain ⟨Φ,hΦ,hl⟩ := CJN.coefficients G J hJ
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  apply markerMoment_price G J P w X q a h hJ hw hh hQ hF hq hf
  exact fun y => chain_bound G J P w (q+1) a y hJ hw hΦ (hl a y)

/-- The paper's growth estimate with an explicit admissible constant. -/
theorem markerMoment_growth (p : ℕ) (hp : 1 ≤ p) (hC : 9*Q*max F 1 ≤ C^2) :
    markerMoment G J X a h P w p ≤ (C*(p:ℝ))^(2*p) := by
  apply (markerMoment_bound G J X a h P w hJ hw hh hQ hF hq hf p hp).trans
  have hm := le_max_right F 1
  have he : F ≤ (max F 1)^p :=
    (le_max_left F 1).trans (le_self_pow₀ hm (Nat.ne_of_gt hp))
  rw [chainMomentPrice,pow_mul]
  apply (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ ((3*(p:ℝ))^2*Q)^p)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg (p:ℝ))]

theorem markerMoment_cap (p : ℕ) {T : ℝ} (hT : 0 < T)
    (ht : 36*((p+1:ℕ):ℝ)^2 * Q ≤ T) :
    markerMoment G J X a h P w (p+1) / T^p ≤ T*F*(1/4:ℝ)^(p+1) :=
  (div_le_div_of_nonneg_right
    (markerMoment_bound G J X a h P w hJ hw hh hQ hF hq hf (p+1) (Nat.succ_pos _))
    (by positivity)).trans (chain_cap_tail p hT hQ hF ht)

end
end IsingCurrent
