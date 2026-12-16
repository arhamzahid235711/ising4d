import Ising4D.formal.PinChainBound
import Ising4D.formal.HitSquare

/-!
# Trimming a mixed-pin test by its second moment

At two ordered visits the previous three-link bound has either
two independent legs or one internal link. Sum its leaf first.
This gives an estimate uniform over arbitrary finite domains.
-/

namespace IsingLattice.Charges.Shifted

noncomputable section

open Narrow PalmEstimate Thermal Thermal.Physical Finset
open IsingCurrent Ordered HitSquare
open scoped Classical

variable {t s β M : ℝ} {S : Finset Site} {g : S → ℝ}

theorem trio_sum (hβ : 0 ≤ β) (hg : ∀ v, 0 ≤ g v) (hM : 0 ≤ M)
    (hl : ∀ y : Site, (∑ v : S, g v * G β (v.val-y)) ≤ M) (x : Site) :
    (∑ v : S, ∑ w : S, g v * g w * trio β x v.val w.val) ≤ 8*M^2 := by
  let b (v : S) := basic β 0 x v.val
  have hb : (∑ v : S, g v * b v) ≤ 2*M := by
    simp only [b,basic,mul_add,sum_add_distrib,two_mul]
    exact add_le_add (hl 0) (hl x)
  have bb : 0 ≤ ∑ v : S, g v * b v := sum_nonneg fun v _ =>
    mul_nonneg (hg v) (basic_nonneg hβ _ _ _)
  have hp : (∑ v : S, ∑ w : S, g v * g w * (b v * b w)) ≤ (2*M)*(2*M) := by
    refine le_trans ?_ (mul_le_mul hb hb bb (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun v _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun w _ => le_of_eq (by ring)
  have he : (∑ v : S, ∑ w : S, g v * g w * (b v * G β (w.val-v.val))) ≤ 2*M*M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hM)
    rw [sum_mul]
    refine sum_le_sum fun v _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl v.val)
      (mul_nonneg (hg v) (basic_nonneg hβ _ _ _)))
    rw [mul_sum]
    exact sum_le_sum fun w _ => le_of_eq (by unfold b; ring)
  have hf : (∑ v : S, ∑ w : S, g v * g w * (b w * G β (v.val-w.val))) ≤ 2*M*M := by
    rw [sum_comm]
    exact le_trans (sum_le_sum fun v _ => sum_le_sum fun w _ =>
      le_of_eq (by rw [mul_comm (g w) (g v)])) he
  simp only [trio,mul_add,sum_add_distrib]
  exact (add_le_add (add_le_add hp he) hf).trans_eq (by ring)

theorem pin_second {a z : S} (h : Scale t s) (hz : z.val = 0)
    (ha : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val)
    (hg : ∀ v, 0 ≤ g v)
    (hl : ∀ y : Site, (∑ v : S, g v * G (betaC-s) (v.val-y)) ≤ T t^14) :
    integral (pinVisit (betaC-s) z a) (fun P => HitSquare.score g P ^ 2) ≤ T t^40 := by
  have hp := h.pos
  have he (v w : S) : both (pinVisit (betaC-s) z a) v w = pinBoth (betaC-s) z a v w := by
    unfold both pinBoth integral
    exact sum_congr rfl fun P _ => by
      by_cases hv : v ∈ P <;> by_cases hw : w ∈ P <;> simp [seen,hv,hw]
  have hb := trio_sum h.cut.subcritical.1 hg (pow_nonneg hp.le _) hl a.val
  rw [integral,second_eq]
  simp_rw [he]
  refine le_trans ?_ (le_trans
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 6*T t^10)) ?_)
  · rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun w _ => ?_
    exact (mul_le_mul_of_nonneg_left (pinBoth_price h hz ha v w)
      (mul_nonneg (hg v) (hg w))).trans_eq (by ring)
  calc
    _ = 48 * T t^38 := by ring
    _ ≤ T t^2 * T t^38 := mul_le_mul_of_nonneg_right
      (le_trans (show (48:ℝ) ≤ T t by linarith only [h.large])
        (le_self_pow₀ h.time.one (by decide))) (by positivity)
    _ = _ := by ring

end
end IsingLattice.Charges.Shifted
