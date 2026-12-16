import Ising4D.formal.PalmCurve

/-!
# Stability of the two Palm equations

The primitive equation contracts in absolute error. The transform
equation then pays a mixed term weighted by the reference transform.
The factor below accumulates exactly the required telescoping bound.
-/

namespace IsingLattice.PalmEstimate

noncomputable section

variable {β a s v w e b : ℝ} {r U : ℕ}

def factor (v s : ℝ) : ℝ := (1+s)^2 + 2*clockPrimitive v s*(1+s)^3

theorem factor_lower (hv : 0 ≤ v) (hs : 0 ≤ s) : (1+s)^2 ≤ factor v s :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (clockPrimitive_nonneg hv hs))
    (by positivity))

theorem factor_upper (hv : 0 ≤ v) (hv' : v ≤ 1) (hs : 0 ≤ s) : factor v s ≤ 5*(1+s)^2 := by
  unfold factor
  linarith only [mul_le_mul_of_nonneg_right (clockPrimitive_bound hv hv' hs)
    (sq_nonneg (1+s))]

theorem factor_jump (hv : 0 ≤ v) (hvw : v ≤ w) (hs : 0 ≤ s)
    (hgap : (w-v)*s ≤ 1) :
    factor v s + curveP v s * (w-v) * (1+s)^3 ≤ factor w s := by
  unfold factor
  linarith only [mul_le_mul_of_nonneg_right (clockPrimitive_step hv hvw hs hgap)
    (show 0 ≤ (1+s)^3 by positivity)]

private theorem multiplier {x : ℝ} (hx : 0 ≤ x ∧ x ≤ s) (hvw : v ≤ w)
    (hgap : (w-v)*s ≤ 1) :
    0 ≤ 1 - (w-v)*x ∧ 1 - (w-v)*x ≤ 1 := by
  have h := sub_nonneg.mpr hvw
  exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hx.2 h).trans hgap),
    sub_le_self _ (mul_nonneg h hx.1)⟩

private theorem contract {x y : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) :
    |x*y| ≤ |x| := by
  rw [abs_mul,abs_of_nonneg hy.1]
  exact mul_le_of_le_one_right (abs_nonneg x) hy.2

theorem primitive_error_step {x y : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hs : 0 ≤ s)
    (hgap : (w-v)*s ≤ 1) (hx : 0 ≤ x ∧ x ≤ s)
    (he : |x - curveQ v s| ≤ e*(1+s)^3)
    (hb : |x - y - (w-v)*x^2/2| ≤ b*(1+s)^3) :
    |y - curveQ w s| ≤ (e+b+(w-v)^2)*(1+s)^3 := by
  have hq := curveQ_bounds hv hs
  have ha : 0 ≤ (x+curveQ v s)/2 ∧ (x+curveQ v s)/2 ≤ s :=
    ⟨by linarith [hx.1,hq.1],by linarith [hx.2,hq.2]⟩
  have h₁ := (contract (x := x-curveQ v s) (multiplier ha hvw hgap)).trans he
  have h₂ := curveQ_step hv hvw hs
  rw [show y-curveQ w s = ((x-curveQ v s)*(1-(w-v)*((x+curveQ v s)/2)) -
      (x-y-(w-v)*x^2/2)) + (curveQ v s-curveQ w s-(w-v)*curveQ v s^2/2) by ring,
    add_mul,add_mul]
  exact (abs_add _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₁ hb)) h₂)

theorem transform_error_step {x y q : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hs : 0 ≤ s)
    (hgap : (w-v)*s ≤ 1) (hq : 0 ≤ q ∧ q ≤ s) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hx : |x - curveP v s| ≤ e*factor v s)
    (hc : |q - curveQ v s| ≤ e*(1+s)^3)
    (hd : |x - y - x*((w-v)*q)| ≤ b*(1+s)^2) :
    |y - curveP w s| ≤ (e+b+(w-v)^2)*factor w s := by
  have h₁ := (contract (x := x-curveP v s) (multiplier hq hvw hgap)).trans hx
  have hp : 0 ≤ curveP v s * (w-v) :=
    mul_nonneg (curveP_bounds hv hs).1 (sub_nonneg.mpr hvw)
  have h₂ := mul_le_mul_of_nonneg_left hc hp
  rw [← abs_of_nonneg hp,← abs_mul] at h₂
  have h₃ := curveP_step hv hvw hs
  rw [show y - curveP w s = (((x-curveP v s)*(1-(w-v)*q) -
      (curveP v s*(w-v))*(q-curveQ v s)) - (x-y-x*((w-v)*q))) +
      (curveP v s-curveP w s-curveP v s*((w-v)*curveQ v s)) by ring]
  refine le_trans ((abs_add _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) hd)) h₃)) ?_
  rw [abs_of_nonneg hp]
  have hl := factor_lower (hv.trans hvw) hs
  linarith only [mul_le_mul_of_nonneg_left (factor_jump hv hvw hs hgap) he,
    mul_le_mul_of_nonneg_left hl hb, mul_le_mul_of_nonneg_left hl (sq_nonneg (w-v))]

/-- A single error budget controls the two transforms at a radius.
Neither distributional convergence nor uniform lower tails are fields
of this predicate. -/
def Stable (β a : ℝ) (r : ℕ) (s e : ℝ) : Prop :=
  |scaled β a r s - curveP (clock β a r) s| ≤ e*factor (clock β a r) s ∧
  |accum β a r s - curveQ (clock β a r) s| ≤ e*(1+s)^3

theorem clock_nonneg (β : ℝ) (ha : 0 < a) (r : ℕ) : 0 ≤ clock β a r :=
  div_nonneg (weightSum_nonneg _ _) ha.le

theorem scaled_initial (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hs : 0 ≤ s) (r : ℕ) :
    0 ≤ 1 - scaled β a r s ∧ 1 - scaled β a r s ≤ clock β a r * s := by
  have hu := div_nonneg hs ha.le
  refine ⟨sub_nonneg.mpr (transform_bounds hβ hG hu _).2,
    le_trans (one_sub_transform hβ hG hu _) (le_of_eq ?_)⟩
  unfold clock
  ring

theorem accum_initial (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hs : 0 ≤ s) (r : ℕ) : s - accum β a r s ≤ clock β a r * s^2 := by
  have h₁ (u : ℝ) : HasDerivAt (fun t => t-accum β a r t) (1-scaled β a r u) u :=
    (hasDerivAt_id u).sub (primitive_deriv hβ hG ha _ _)
  have h₂ (u : ℝ) (hu : 0 ≤ u) (hus : u ≤ s) :
      |1-scaled β a r u| ≤ clock β a r*s := by
    have ht := scaled_initial hβ hG ha hu r
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans (mul_le_mul_of_nonneg_left hus (clock_nonneg β ha r))
  have hz : (0:ℝ)-accum β a r 0 = 0 := by simp [accum,primitive_zero]
  have he := integrate_error (F := fun t => t-accum β a r t) hs hz h₁ h₂
  rw [mul_assoc,← sq] at he
  exact (le_abs_self _).trans he

/-- At the initial radius it suffices to compare both transforms to
one. A Taylor estimate of order two at this radius is unnecessary. -/
theorem stable_initial (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hs : 0 ≤ s) (r : ℕ) : Stable β a r s (clock β a r) := by
  have hv := clock_nonneg β ha r
  constructor
  · have ht := scaled_initial hβ hG ha hs r
    have h₁ := curveP_initial hv hs
    have h₂ := (curveP_bounds hv hs).2
    refine le_trans (b := clock β a r * s) (abs_le.mpr ⟨?_,?_⟩) ?_
    · linarith [ht.2]
    · linarith [ht.1]
    · exact mul_le_mul_of_nonneg_left
        (le_trans (by nlinarith [sq_nonneg s] : s ≤ (1+s)^2) (factor_lower hv hs)) hv
  · have h₁ := accum_initial hβ hG ha hs r
    have h₂ := curveQ_initial hv hs
    have h₃ := (curveQ_bounds hv hs).2
    have h₄ : accum β a r s ≤ s := (primitive_bounds hβ hG ha hs _).2
    refine le_trans (b := clock β a r * s^2) (abs_le.mpr ⟨?_,?_⟩) ?_
    · linarith
    · linarith
    · exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s,pow_nonneg hs 3]) hv

theorem Stable.mono (h : Stable β a r s e) (ha : 0 < a) (hs : 0 ≤ s) (he : e ≤ b) :
    Stable β a r s b :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right he
    ((sq_nonneg _).trans (factor_lower (clock_nonneg β ha r) hs))),
   h.2.trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

theorem Stable.bound (h : Stable β a r s e) (ha : 0 < a) (hs : 0 ≤ s) (he : 0 ≤ e)
    (ht : clock β a r ≤ 1) :
    |scaled β a r s - curveP (clock β a r) s| ≤ 5*e*(1+s)^2 := by
  exact h.1.trans ((mul_le_mul_of_nonneg_left
    (factor_upper (clock_nonneg β ha r) ht hs) he).trans (le_of_eq (by ring)))

theorem clock_mono (β : ℝ) (ha : 0 < a) (hr : r ≤ U) :
    clock β a r ≤ clock β a U :=
  div_le_div_of_nonneg_right (weightSum_mono β (box_mono hr)) ha.le

/-- The clock-step square is the algebraic remainder of the reference
curve. The cost term comes from the actual Ising one-step estimate. -/
theorem Stable.next {L : ℕ} {d M δ : ℝ}
    (h : Stable β a r s e) (he : 0 ≤ e)
    (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a) (hs : 0 ≤ s)
    (hl : L ≤ r) (hr : r ≤ U) (hm : CountTV β L r U δ) (hM : 0 < M)
    (hat : weightSum β (box U) ≤ a) (hda : d ≤ a)
    (hd : weightSum β (radialBand U (2*U)) ≤ d)
    (h₁ : weightSum β (radialBand L r) ≤ 2*d)
    (h₂ : weightSum β (radialBand r U) ≤ 2*d)
    (hgap : (clock β a U - clock β a r)*s ≤ 1) :
    Stable β a U s (e + cost β a δ M d L r U + (clock β a U - clock β a r)^2) := by
  obtain ⟨hp,hq⟩ := evolution_step hβ hG hl hr hm ha hs hM hat hda hd h₁ h₂
  have hv := clock_nonneg β ha r
  have hw := clock_mono β ha hr
  have hu : 0 ≤ accum β a r s ∧ accum β a r s ≤ s := primitive_bounds hβ hG ha hs _
  have hb := cost_nonneg (countTV_nonneg hm) ha hM β d L r U
  exact ⟨transform_error_step hv hw hs hgap hu he hb h.1 h.2 hp,
    primitive_error_step hv hw hs hgap hu h.2 hq⟩

end
end IsingLattice.PalmEstimate
