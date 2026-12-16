import Ising4D.formal.PalmEvolution

/-!
# The Gamma Laplace curve and its exact one-step remainders

Everything in this file is algebraic. The primitive in the clock
variable controls the accumulated mixed error by telescoping. This
avoids a quadrature estimate near the first clock increments.
-/

namespace IsingLattice.PalmEstimate

noncomputable section

variable {s v w : ℝ}

def denom (v s : ℝ) : ℝ := 1+v*s/2

def curveP (v s : ℝ) : ℝ := 1/(denom v s)^2

def curveQ (v s : ℝ) : ℝ := s/denom v s

/-- Primitive of the reference transform with respect to v. -/
def clockPrimitive (v s : ℝ) : ℝ := v/denom v s

theorem denom_lower (hv : 0 ≤ v) (hs : 0 ≤ s) : 1 ≤ denom v s := by
  unfold denom
  exact le_add_of_nonneg_right (by positivity)

theorem denom_pos (hv : 0 ≤ v) (hs : 0 ≤ s) : 0 < denom v s :=
  zero_lt_one.trans_le (denom_lower hv hs)

theorem curveP_bounds (hv : 0 ≤ v) (hs : 0 ≤ s) : 0 ≤ curveP v s ∧ curveP v s ≤ 1 := by
  have he := denom_lower hv hs
  exact ⟨div_nonneg zero_le_one (sq_nonneg _), div_le_one_of_le₀
    (one_le_pow₀ he) (sq_nonneg _)⟩

theorem curveQ_bounds (hv : 0 ≤ v) (hs : 0 ≤ s) : 0 ≤ curveQ v s ∧ curveQ v s ≤ s :=
  ⟨div_nonneg hs (denom_pos hv hs).le, div_le_self hs (denom_lower hv hs)⟩

private theorem reciprocal_error {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2*t - (1 - 1/(1+t)^2) ∧ 2*t - (1 - 1/(1+t)^2) ≤ 3*t^2 := by
  have hp : 0 < (1+t)^2 := by positivity
  rw [show 2*t - (1 - 1/(1+t)^2) = t^2 * (3+2*t) / (1+t)^2 by field_simp; ring]
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_⟩
  rw [mul_comm 3 (t^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)

theorem curveP_initial (hv : 0 ≤ v) (hs : 0 ≤ s) : 1 - curveP v s ≤ v*s := by
  have ht := (reciprocal_error (show 0 ≤ v*s/2 by positivity)).1
  unfold curveP denom
  linarith

theorem curveQ_initial (hv : 0 ≤ v) (hs : 0 ≤ s) : s - curveQ v s ≤ v*s^2 := by
  have hd := denom_lower hv hs
  have hp := denom_pos hv hs
  unfold curveQ
  rw [show s - s / denom v s = v*s^2/2 / denom v s by
    field_simp
    unfold denom
    ring]
  exact (div_le_self (by positivity) hd).trans (by nlinarith [mul_nonneg hv (sq_nonneg s)])

private theorem denom_step (hv : 0 ≤ v) (hs : 0 ≤ s) (w : ℝ) :
    denom w s = denom v s * (1+(w-v)*curveQ v s/2) := by
  have hp := denom_pos hv hs
  unfold curveQ
  field_simp
  unfold denom
  ring

theorem curveP_step (hv : 0 ≤ v) (hvw : v ≤ w) (hs : 0 ≤ s) :
    |curveP v s - curveP w s - curveP v s * ((w-v) * curveQ v s)| ≤
      (w-v)^2 * (1+s)^2 := by
  let t := (w-v)*curveQ v s/2
  have hq := curveQ_bounds hv hs
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr hvw) hq.1) (by norm_num)
  have htu : t ≤ (w-v)*(1+s)/2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [hq.2] : curveQ v s ≤ 1+s) (sub_nonneg.mpr hvw)) (by norm_num)
  have hp := curveP_bounds hv hs
  have hstep : curveP w s = curveP v s * (1/(1+t)^2) := by
    unfold curveP
    rw [denom_step hv hs w, mul_pow]
    simp only [t,one_div,mul_inv]
  have hd := reciprocal_error ht
  rw [hstep,show curveP v s - curveP v s * (1/(1+t)^2) -
      curveP v s * ((w-v)*curveQ v s) =
      -(curveP v s * (2*t - (1 - 1/(1+t)^2))) by unfold t; ring,
    abs_neg,abs_of_nonneg (mul_nonneg hp.1 hd.1)]
  refine le_trans (mul_le_of_le_one_left hd.1 hp.2) (le_trans hd.2 ?_)
  linarith only [pow_le_pow_left₀ ht htu 2, sq_nonneg t]

theorem curveQ_step (hv : 0 ≤ v) (hvw : v ≤ w) (hs : 0 ≤ s) :
    |curveQ v s - curveQ w s - (w-v) * (curveQ v s)^2 / 2| ≤
      (w-v)^2 * (1+s)^3 := by
  let t := (w-v)*curveQ v s/2
  have hq := curveQ_bounds hv hs
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr hvw) hq.1) (by norm_num)
  have htu : t ≤ (w-v)*(1+s)/2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [hq.2] : curveQ v s ≤ 1+s) (sub_nonneg.mpr hvw)) (by norm_num)
  have hstep : curveQ w s = curveQ v s / (1+t) := by
    unfold curveQ
    rw [denom_step hv hs w, div_div]
  have hp : 0 < 1+t := by positivity
  rw [hstep,show (w-v)*(curveQ v s)^2 / 2 = curveQ v s * t by unfold t; ring,
    show curveQ v s - curveQ v s / (1+t) - curveQ v s * t =
      -(curveQ v s * t^2 / (1+t)) by field_simp; ring,
    abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg hq.1 (sq_nonneg _)) hp.le)]
  refine le_trans (div_le_self (mul_nonneg hq.1 (sq_nonneg _)) (by linarith : 1 ≤ 1+t)) ?_
  have hk : t^2 ≤ (w-v)^2*(1+s)^2 := by
    linarith only [pow_le_pow_left₀ ht htu 2, sq_nonneg t]
  exact (mul_le_mul (by linarith [hq.2] : curveQ v s ≤ 1+s)
    hk (sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem clockPrimitive_nonneg (hv : 0 ≤ v) (hs : 0 ≤ s) : 0 ≤ clockPrimitive v s :=
  div_nonneg hv (denom_pos hv hs).le

theorem clockPrimitive_bound (hv : 0 ≤ v) (hv' : v ≤ 1) (hs : 0 ≤ s) :
    clockPrimitive v s * (1+s) ≤ 2 := by
  rw [clockPrimitive, div_mul_eq_mul_div]
  apply (div_le_iff₀ (denom_pos hv hs)).mpr
  unfold denom
  linarith

theorem clockPrimitive_step (hv : 0 ≤ v) (hvw : v ≤ w) (hs : 0 ≤ s)
    (hgap : (w-v)*s ≤ 1) :
    curveP v s * (w-v) ≤ 2 * (clockPrimitive w s - clockPrimitive v s) := by
  have hp := denom_pos hv hs
  have hq := denom_pos (hv.trans hvw) hs
  have hd : clockPrimitive w s - clockPrimitive v s =
      (w-v)/(denom v s * denom w s) := by
    unfold clockPrimitive
    field_simp
    unfold denom
    ring
  have hb : denom w s ≤ 2 * denom v s := by
    unfold denom
    linarith [mul_nonneg hv hs]
  rw [hd,curveP,one_div,inv_mul_eq_div,← mul_div_assoc,
    div_le_div_iff₀ (pow_pos hp 2) (mul_pos hp hq)]
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg (sub_nonneg.mpr hvw) hp.le)]

end
end IsingLattice.PalmEstimate
