import Ising4D.formal.RemovalBond
import Ising4D.formal.RemovalPrice
import Ising4D.formal.PinRemoval
import Ising4D.formal.PinTrim

/-!
# Averaging the ordered loss in the generating two-current law

The local price and the leading score are averaged jointly. Only
the additive error uses the crude polynomial mean of the total
visit score. Both estimates are in the full pin units.
-/

namespace IsingLattice.Charges.Removal

noncomputable section
open Finset Narrow Thermal PalmEstimate
open IsingCurrent Ordered
open scoped Classical

variable {S : Finset Site} {t s K : ℝ} {z x y : S}

theorem residue_scalar {H J E M R : ℝ} (hH : 100 ≤ H)
    (hE : 0 ≤ J*E) (he : J*E * H^50 ≤ 1) (hm : M ≤ 1 + H^40) (hr : R ≤ 1/H^7) :
    J*E*M + 2*R ≤ 4*(1/H^7) := by
  have hp : 0 < H := by linarith
  have ho : 1 ≤ H := by linarith
  have hk : J*E*H^40 ≤ 1/H^7 := by
    rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ho (by decide : 40+7 ≤ 50)) hE).trans he
  have hh : M ≤ 2*H^40 := by linarith only [hm,one_le_pow₀ ho (n:=40)]
  linarith only [hk,hr,mul_le_mul_of_nonneg_left hh hE]

theorem overall_scalar {H J L R β K B D : ℝ} (hH : 100 ≤ H)
    (hj : 0 ≤ J) (hu : 2*J ≤ H) (hb : 0 ≤ β) (hc : β*32 ≤ H)
    (hl : L ≤ K/B^2 * D + 1/H^8) (hr : R ≤ 4*(1/H^7)) :
    2*J*L + β*32*R ≤ (2*J*K)/B^2 * D + 1/H^4 := by
  have hp : 0 < H := by linarith
  have h₀ : 1 ≤ H := by linarith
  have h₁ : 1/H^8 ≤ 1/H^7 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₀ (by decide))
  have h₂ : 5*(H*(1/H^7)) ≤ 1/H^4 := by
    have hh : 5 ≤ H^2 := by linarith only [hH,sq_nonneg (H-100)]
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ H*(1/H^7))).trans_eq
      (by field_simp; ring)
  have h₃ := mul_le_mul_of_nonneg_left (hl.trans (add_le_add le_rfl h₁)) (by positivity : 0 ≤ 2*J)
  rw [mul_add,show 2*J*(K/B^2*D) = 2*J*K/B^2*D by ring] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ β*32)
  linarith only [h₃,h₄,h₂,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1/H^7),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/H^7)]

theorem Frame.noise (h : Frame t s K z y)
    (hx : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x.val)
    (he : rootCost (betaC/2) * firstError t * T t^50 ≤ 1)
    (hr : integral (pinVisit (betaC-s) z x) (raw t s x.val y.val) ≤ 1/T t^7) :
    integral (pinVisit (betaC-s) z x) (residue t s x.val y.val) ≤ 4*(1/T t^7) := by
  have hγ := h.site.scale.lower
  have hm := Shifted.pin_mean h.scale h.centre hx h.pin (volume s y.val)
    (fun P => ⟨volume_nonneg hγ _ _,le_rfl⟩)
  refine le_trans ?_ (residue_scalar h.scale.large (mul_nonneg h.root.pos.le h.error) he hm hr)
  simp only [integral,residue,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun P _ => le_of_eq (by ring)

theorem Frame.average {C : ℝ} (h : Frame t s K z y)
    (hx : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x.val)
    (he : rootCost (betaC/2) * firstError t * T t^50 ≤ 1)
    (hu : 2*rootCost (betaC/2) ≤ T t) (hc : (betaC-s)*32 ≤ T t)
    (hr : integral (pinVisit (betaC-s) z x) (raw t s x.val y.val) ≤ 1/T t^7)
    (hl : integral (pinVisit (betaC-s) z x) (fun P =>
      localMark (betaC-s) S z (radius 430 t) (radius 425 t) P * source t s x.val y.val P) ≤
      C/(B t)^2 * dualTail (betaC-s) x.val y.val (radius 400 t) + 1/T t^8) :
    RemovalAt (betaC-s) z x y (radius 385 t) (radius 400 t)
      (2*rootCost (betaC/2)*C/B t^2) (1/T t^4) := by
  have hγ := h.site.scale.lower
  have hs := h.scale.cut.subcritical.2.2
  unfold RemovalAt
  refine le_trans ?_ (overall_scalar h.scale.large h.root.pos.le hu hγ hc hl (h.noise hx he hr))
  simp only [integral,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun P _ =>
    (mul_le_mul_of_nonneg_left (h.cost x.val P) (pinVisit_nonneg hγ hs z x P)).trans_eq (by ring)

end
end IsingLattice.Charges.Removal
