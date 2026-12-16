import Ising4D.formal.ObstacleWindow
import Ising4D.formal.ShiftedSum

/-!
# Squared norm of the full pinned visit majorant

The two terms without the inverse pole denominator are retained.
The resulting bound is uniform under all translations, including
the coincidence of the two poles in an obstacle estimate.
-/

namespace IsingLattice.Charges.Shifted

noncomputable section

open Real Finset Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical

variable {t s : ℝ} {x y : Site}

theorem pinKernel_upper (h : Scale t s)
    (hx : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x) (v : Site) :
    pinKernel (betaC-s) x v ≤ 3*T t^10 * basic (betaC-s) 0 x v := by
  have he := (displaced h (a:=0) (by simp [l1]) hx).major v
  have hn := G_nonneg h.cut.subcritical.1 v
  have hw := G_nonneg h.cut.subcritical.1 (v-x)
  have hb := le_mul_of_one_le_left (add_nonneg hn hw) (one_le_pow₀ h.time.one (n:=10))
  simp only [weighted,pinKernel,ratioCost,basic,sub_zero] at he ⊢
  linarith only [he,hb,hw]

theorem pinKernel_sq (h : Scale t s)
    (hx : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x) (H : Finset Site) :
    (∑ v ∈ H, pinKernel (betaC-s) x v ^ 2) ≤ 36*T t^22 := by
  have hβ := h.cut.subcritical.1
  calc
    _ ≤ ∑ v ∈ H, (3*T t^10)^2 * basic (betaC-s) 0 x v ^ 2 := by
      refine sum_le_sum fun v _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (pinKernel_nonneg hβ _ _) (pinKernel_upper h hx v) _
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := double_square_sum (square_sum h H 0) (square_sum h H x)
      exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (3*T t^10))).trans_eq (by ring)

theorem pinKernel_leaf (h : Scale t s)
    (hx : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x)
    (H : Finset Site) (y : Site) :
    (∑ v ∈ H, pinKernel (betaC-s) x v * G (betaC-s) (v-y)) ≤ T t^14 := by
  have ht := h.pos
  apply (mul_le_mul_left (pow_pos ht 10)).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ v ∈ H, (pinKernel (betaC-s) x v ^ 2 + T t^20 * G (betaC-s) (v-y)^2) := by
      refine sum_le_sum fun v _ => ?_
      linarith only [sq_nonneg (pinKernel (betaC-s) x v - T t^10 * G (betaC-s) (v-y)),
        sq_nonneg (pinKernel (betaC-s) x v),sq_nonneg (T t^10 * G (betaC-s) (v-y))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      have hh := h.large.trans (le_self_pow₀ h.time.one (by decide : 2 ≠ 0))
      linarith only [pinKernel_sq h hx H,mul_le_mul_of_nonneg_left (square_sum h H y)
        (pow_nonneg ht.le 20),mul_le_mul_of_nonneg_right hh (pow_nonneg ht.le 22),
        pow_nonneg ht.le 22]

theorem pinKernel_cross (h : Scale t s)
    (hx : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x)
    (hy : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) y)
    (H : Finset Site) (u : Site) :
    (∑ v ∈ H, pinKernel (betaC-s) x v * pinKernel (betaC-s) y (v+u)) ≤ 36*T t^22 := by
  have hh := pinKernel_sq h hy (H.map (shift u))
  rw [sum_map] at hh
  have hu : 2 * (∑ v ∈ H, pinKernel (betaC-s) x v * pinKernel (betaC-s) y (v+u)) ≤
      (∑ v ∈ H, pinKernel (betaC-s) x v ^ 2) + (∑ v ∈ H, pinKernel (betaC-s) y (shift u v) ^ 2) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun v _ => by
      change _ ≤ _ + pinKernel (betaC-s) y (v+u) ^ 2
      linarith only [sq_nonneg (pinKernel (betaC-s) x v-pinKernel (betaC-s) y (v+u))]
  linarith only [hu,pinKernel_sq h hx H,hh]

end
end IsingLattice.Charges.Shifted
