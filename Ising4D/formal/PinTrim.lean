import Ising4D.formal.PinTrioMoment
import Ising4D.formal.ObstacleKernel
import Ising4D.formal.Peierls

/-!
# Unbounded exterior scores under the pinned visit measure

Scale a truncated score into the unit interval and apply the joint
comparison once. The complement of the truncation costs its second
moment divided by the cap, before any normalisation by a price.
-/

namespace IsingLattice.Charges.Shifted

noncomputable section

open Narrow PalmEstimate Thermal Thermal.Physical Finset
open IsingCurrent Ordered HitSquare
open scoped Classical

variable {t s : ℝ} {S : Finset Site} {a z : S} {y : Site}

theorem pin_moment (h : Scale t s) (hz : z.val = 0)
    (ha : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val)
    (hy : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) y)
    (F : Set S → ℝ) (hf : ∀ P, 0 ≤ F P ∧ F P ≤
      HitSquare.score (fun v : S => pinKernel (betaC-s) y v.val) P) :
    integral (pinVisit (betaC-s) z a) (fun P => F P ^ 2) ≤ T t^40 := by
  have hβ := h.cut.subcritical.1
  have hs := h.cut.subcritical.2.2
  have hl (q : Site) :
      (∑ v : S, pinKernel (betaC-s) y v.val * G (betaC-s) (v.val-q)) ≤ T t^14 := by
    simpa only [← sum_attach S (fun v => pinKernel (betaC-s) y v * G (betaC-s) (v-q))]
      using pinKernel_leaf h hy S q
  refine le_trans ?_ (pin_second h hz ha (fun v : S => pinKernel_nonneg hβ y v.val) hl)
  exact sum_le_sum fun P _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hf P).1 (hf P).2 _) (pinVisit_nonneg hβ hs z a P)

theorem pin_mean (h : Scale t s) (hz : z.val = 0)
    (ha : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val)
    (hy : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) y)
    (F : Set S → ℝ) (hf : ∀ P, 0 ≤ F P ∧ F P ≤
      HitSquare.score (fun v : S => pinKernel (betaC-s) y v.val) P) :
    integral (pinVisit (betaC-s) z a) F ≤ 1 + T t^40 := by
  have hβ := h.cut.subcritical.1
  have hs := h.cut.subcritical.2.2
  refine le_trans ?_ (add_le_add (pinVisit_mass hβ hs z a) (pin_moment h hz ha hy F hf))
  rw [integral,integral,← sum_add_distrib]
  exact sum_le_sum fun P _ => by
    simpa only [mul_one,mul_add] using mul_le_mul_of_nonneg_left
      (show F P ≤ 1 + F P ^ 2 by linarith only [sq_nonneg (1-F P),sq_nonneg (F P)])
      (pinVisit_nonneg hβ hs z a P)

theorem trim_raw {A : Type*} [Fintype A] {μ f u : A → ℝ} {M L p δ : ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ L)
    (hL : 0 ≤ L) (hp : 0 ≤ p) (hM : 0 < M)
    (h : integral μ (fun x => u x * (min (f x) M / M)) ≤
      p * integral μ (fun x => min (f x) M / M) + δ) :
    integral μ (fun x => u x * f x) ≤ p * integral μ f +
      (M*δ + L/M * integral μ (fun x => f x^2)) := by
  have hk := mul_le_mul_of_nonneg_left h hM.le
  have he (x : A) :
      u x * f x ≤ M * (u x * (min (f x) M / M)) + L/M * (f x)^2 := by
    rw [mul_left_comm,mul_div_cancel₀ _ hM.ne']
    rcases le_total (f x) M with hl|hl
    · rw [min_eq_left hl]
      exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hL hM.le) (sq_nonneg _))
    rw [min_eq_right hl]
    refine le_add_of_nonneg_of_le (mul_nonneg (hu x).1 hM.le) ?_
    have hy := mul_le_mul_of_nonneg_right (hu x).2 (hf x)
    rw [div_mul_eq_mul_div,le_div_iff₀ hM]
    exact (mul_le_mul_of_nonneg_right hy hM.le).trans
      ((mul_le_mul_of_nonneg_left hl (mul_nonneg hL (hf x))).trans_eq (by ring))
  calc
    _ ≤ M * integral μ (fun x => u x * (min (f x) M / M)) +
        L/M * integral μ (fun x => f x^2) := by
      simp only [integral,mul_sum,← sum_add_distrib]
      exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (he x) (hμ x)).trans_eq (by ring)
    _ ≤ _ := by
      refine (add_le_add_right hk _).trans ?_
      rw [mul_add,← add_assoc,mul_left_comm M p]
      apply add_le_add_right
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ hp
      rw [integral,integral,mul_sum]
      exact sum_le_sum fun x _ => by
        rw [mul_left_comm M,mul_div_cancel₀ _ hM.ne']
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hμ x)

def BoundCovariance (t s : ℝ) (z a : S) : Prop :=
  ∀ F : Set S → ℝ, (∀ P, 0 ≤ F P ∧ F P ≤ 1) →
    (∀ P Q, (∀ v : S, radius 390 t < maxRadius v.val → (v ∈ P ↔ v ∈ Q)) → F P = F Q) →
    integral (pinVisit (betaC-s) z a)
      (fun P => localMark (betaC-s) S z (radius 430 t) (radius 425 t) P * F P) ≤
      markPrice (betaC-s) S z (radius 430 t) (radius 425 t) *
        integral (pinVisit (betaC-s) z a) F + 1/T t^150

theorem pin_trim (h : Scale t s) (hz : z.val = 0)
    (ha : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val)
    (hy : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) y)
    (hc : BoundCovariance t s z a)
    (F : Set S → ℝ) (hf : ∀ P, 0 ≤ F P ∧ F P ≤
      HitSquare.score (fun v : S => pinKernel (betaC-s) y v.val) P)
    (hl : ∀ P Q, (∀ v : S, radius 390 t < maxRadius v.val → (v ∈ P ↔ v ∈ Q)) → F P = F Q) :
    integral (pinVisit (betaC-s) z a)
      (fun P => localMark (betaC-s) S z (radius 430 t) (radius 425 t) P * F P) ≤
      markPrice (betaC-s) S z (radius 430 t) (radius 425 t) *
        integral (pinVisit (betaC-s) z a) F + 1/T t^48 := by
  have hβ := h.cut.subcritical.1
  have hs := h.cut.subcritical.2.2
  have ht := h.pos
  have hm := pow_pos ht 100
  have hu (P) :
      0 ≤ localMark (betaC-s) S z (radius 430 t) (radius 425 t) P ∧
      localMark (betaC-s) S z (radius 430 t) (radius 425 t) P ≤ T t^2 := by
    have he := localMark_bounds hβ hs z (radius 430 t) (radius 425 t) P
    refine ⟨he.1,he.2.trans ?_⟩
    linarith only [h.cut.subcritical.2.1,betaC_upper,h.large,sq_nonneg (T t - 100)]
  have hp : 0 ≤ markPrice (betaC-s) S z (radius 430 t) (radius 425 t) :=
    sum_nonneg fun P _ => mul_nonneg (markedVolume_nonneg S hβ hs z P) (hu P).1
  let f (P : Set S) := min (F P) (T t^100) / T t^100
  have hf' (P : Set S) : 0 ≤ f P ∧ f P ≤ 1 :=
    ⟨div_nonneg (le_min (hf P).1 hm.le) hm.le,(div_le_one hm).mpr (min_le_right _ _)⟩
  have hl' := hc f hf' (fun P Q hPQ => by unfold f; rw [hl P Q hPQ])
  refine (trim_raw (pinVisit_nonneg hβ hs z a) (fun P => (hf P).1) hu
    (sq_nonneg _) hp hm hl').trans (add_le_add le_rfl ?_)
  have hu' := pin_moment h hz ha hy F hf
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ T t^2/T t^100))).trans ?_
  have h₂ : 2 ≤ T t^2 := by linarith only [h.large,sq_nonneg (T t-100)]
  calc
    _ = 1/T t^50 + 1/T t^58 := by field_simp; ring
    _ ≤ 1/T t^50 + 1/T t^50 := add_le_add le_rfl
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.time.one (by decide)))
    _ ≤ _ := by
      rw [← two_mul]
      exact (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 1/T t^50)).trans_eq
        (by field_simp; ring)

end
end IsingLattice.Charges.Shifted
