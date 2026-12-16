import Ising4D.formal.PalmMoment

/-!
# Quantitative reciprocal moments at a finite radius

Use the primitive already controlled by the discrete equations.
Its difference from the reciprocal is a nonnegative exponentially
weighted reciprocal. One inverse moment strictly above order one
controls the entire difference without a further integration.
-/

namespace IsingLattice.PalmEstimate

open IsingCurrent
open scoped Classical
noncomputable section

variable {β a d p s B x : ℝ} {U n : ℕ} {R : ℕ → ℕ}

private theorem exp_power (hx : 0 < x) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    Real.exp (-x) ≤ x^(1-p) := by
  have he : x^(p-1) ≤ Real.exp x := by
    by_cases h : x ≤ 1
    · exact (Real.rpow_le_one hx.le h (sub_nonneg.mpr hp)).trans
        ((by linarith : 1 ≤ x+1).trans (Real.add_one_le_exp _))
    · have hk := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h)
        (by linarith : p-1 ≤ 1)
      rw [Real.rpow_one] at hk
      exact hk.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [Real.exp_neg,show (1:ℝ)-p = -(p-1) by ring,Real.rpow_neg hx.le]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx _) he

theorem reciprocal_point (ha : 0 < a) (hs : 0 < s) (hx : 0 < x)
    (hp : 1 ≤ p) (hp' : p ≤ 2) :
    0 ≤ a/x - kernel a s x ∧
      a/x - kernel a s x ≤ s^(1-p) * (a/x)^p := by
  have he : a/x - kernel a s x = (a/x)*Real.exp (-(s/(a/x))) := by
    rw [kernel,if_neg hx.ne',palmExp,show s/a*x = s/(a/x) by field_simp]
    ring
  rw [he]
  have hy := div_pos ha hx
  refine ⟨mul_nonneg hy.le (Real.exp_pos _).le, ?_⟩
  refine (mul_le_mul_of_nonneg_left (exp_power (div_pos hs hy) hp hp') hy.le).trans
    (le_of_eq ?_)
  rw [Real.div_rpow hs.le hy.le,Real.rpow_sub hy,Real.rpow_one]
  have ht := Real.rpow_pos_of_pos hy p
  field_simp
  ring

theorem primitive_reciprocal (hβ : 0 ≤ β) (hG : Summable (G β))
    (ha : 0 < a) (hs : 0 < s) (hp : 1 ≤ p) (hp' : p ≤ 2) (U : ℕ) :
    |mean β (fun P => a/commonCount (box U) P) - accum β a U s| ≤
      s^(1-p) * mean β (fun P => (a/commonCount (box U) P)^p) := by
  let W := commonLaw β 0
  let X := commonCount (box U)
  let F (P : PalmPair) := W P * (a / X P)
  let Y (P : PalmPair) := W P * (a / X P)^p
  let Z (P : PalmPair) := W P * (a / X P - kernel a s (X P))
  have hi (t : ℝ) (ht : 0 ≤ t) : Summable (fun P => W P * (a/X P)^t) :=
    reciprocal_summable (observations hβ hG) X (commonCount_ge_one hβ U) ha ht
  have hF : Summable F := by simpa only [F,Real.rpow_one] using hi 1 zero_le_one
  have hY : Summable Y := hi p (zero_le_one.trans hp)
  have hz (P) : 0 ≤ Z P ∧ Z P ≤ s^(1-p)*Y P := by
    by_cases h : W P = 0
    · simp [Z,Y,h]
    · have hx : 0 < X P := zero_lt_one.trans_le (commonCount_ge_one hβ U P h)
      have ht := reciprocal_point ha hs hx hp hp'
      unfold Z Y
      rw [mul_left_comm (s^(1-p))]
      exact ⟨mul_nonneg (commonLaw_nonneg hβ _ _) ht.1,
        mul_le_mul_of_nonneg_left ht.2 (commonLaw_nonneg hβ _ _)⟩
  have hZ : Summable Z := Summable.of_nonneg_of_le (fun P => (hz P).1)
    (fun P => (hz P).2) (hY.mul_left _)
  have he : accum β a U s = (∑' P, F P) - ∑' P, Z P := by
    rw [← hF.tsum_sub hZ]
    refine tsum_congr fun P => ?_
    change W P * kernel a s (X P) = W P * (a/X P) - W P*(a/X P - kernel a s (X P))
    ring
  change |(∑' P,F P) - accum β a U s| ≤ s^(1-p) * ∑' P, Y P
  rw [he,sub_sub_cancel,abs_of_nonneg (tsum_nonneg (fun P => (hz P).1)),← tsum_mul_left]
  exact hZ.tsum_le_tsum (fun P => (hz P).2) (hY.mul_left _)

theorem mesh_primitive (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hd : 0 < d) (hda : d ≤ a) (hs : 0 ≤ s) (hn : (n:ℝ)*d ≤ a)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) = a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n) :
    |accum β a (R (n+1)) s - curveQ 1 s| ≤ 2107*(d/a)*(1+s)^3 := by
  have hv := div_pos hd ha
  by_cases hu : 2*(d/a)*s ≤ 1
  · have he := (stable_mesh hβ hG ha hd hda hs hu hR ht.le hstart h le_rfl).2
    rw [show clock β a (R (n+1)) = 1 by rw [clock,ht,div_self ha.ne']] at he
    have hi : (n:ℝ)*(d/a) ≤ 1 := by rwa [← mul_div_assoc,div_le_one ha]
    exact he.trans (mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_right hi hv.le]) (by positivity))
  · have hk : 0 ≤ accum β a (R (n+1)) s ∧ accum β a (R (n+1)) s ≤ s :=
      primitive_bounds hβ hG ha hs _
    have hq := curveQ_bounds zero_le_one hs
    have hg : s^2 ≤ (1+s)^3 := by nlinarith [sq_nonneg s,pow_nonneg hs 3]
    refine le_trans (b := s) (abs_le.mpr
      ⟨by linarith [hk.1,hq.2],by linarith [hk.2,hq.1]⟩) ?_
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hu) hs,
      mul_le_mul_of_nonneg_left hg hv.le, mul_nonneg hv.le (sq_nonneg s)]

theorem curveQ_tail (hs : 0 < s) : |curveQ 1 s - 2| ≤ 4/s := by
  rw [abs_sub_comm,abs_of_nonneg,curveQ,denom]
  · rw [show 2-s/(1+1*s/2) = 4/(s+2) by field_simp; ring]
    exact div_le_div_of_nonneg_left (by norm_num) hs (by linarith)
  · change 0 ≤ 2 - s/(1+1*s/2)
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith

/-- The reciprocal estimate needs any one moment exponent above 1,
independently of the convergence of the Laplace transform. -/
theorem reciprocal_bound (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hd : 0 < d) (hda : d ≤ a) (hs : 0 < s) (hn : (n:ℝ)*d ≤ a)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) = a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n)
    (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hB : mean β (fun P => (a/commonCount (box (R (n+1))) P)^p) ≤ B) :
    |2 * visitBubble β (R (n+1)) *
      mean β (fun P => 1/commonCount (box (R (n+1))) P) - 1| ≤
        (s^(1-p)*B + 2107*(d/a)*(1+s)^3 + 4/s) / 2 := by
  let U := R (n+1)
  let m := mean β (fun P => a/commonCount (box U) P)
  have h₁ : |m - accum β a U s| ≤ s^(1-p)*B :=
    (primitive_reciprocal hβ hG ha hs hp hp' U).trans
      (mul_le_mul_of_nonneg_left hB (by positivity))
  have h₂ := mesh_primitive hβ hG ha hd hda hs.le hn hR ht hstart h
  have h₃ := curveQ_tail hs
  have he : |m-2| ≤ s^(1-p)*B + 2107*(d/a)*(1+s)^3 + 4/s :=
    (abs_sub_le _ (curveQ 1 s) _).trans (add_le_add
      ((abs_sub_le _ (accum β a U s) _).trans (add_le_add h₁ h₂)) h₃)
  have hv : 4*visitBubble β U = a := by rw [← weightSum_box]; exact ht
  have hm : m = a * mean β (fun P => 1/commonCount (box U) P) := by
    rw [← mean_const_mul]
    unfold m
    congr 1
    funext P
    ring
  have hl : 2*visitBubble β U * mean β (fun P => 1/commonCount (box U) P) - 1 =
      (m-2)/2 := by
    rw [hm,← hv]
    ring
  rw [hl,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right he (by norm_num)

variable {ε H : ℝ}

private theorem reciprocal_powers (ha : 1 ≤ a) (hε : 0 ≤ ε)
    (hp : 2 - 4*ε ≤ p) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (ht : d/a ≤ H*a^(-1+ε)) :
    let s := a^((1:ℝ)/4)
    (s^(1-p)*B + 2107*(d/a)*(1+s)^3 + 4/s) / 2 ≤
      ((B+16856*H+4)/2)*a^(-1/4+ε) := by
  intro s
  have hp' := zero_lt_one.trans_le ha
  have hs : 1 ≤ s := Real.one_le_rpow ha (by norm_num)
  have hp₁ : s^(1-p) ≤ a^(-1/4+ε) := by
    unfold s
    rw [← Real.rpow_mul hp'.le]
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  have hp₂ : a^(-1+ε) * s^3 = a^(-1/4+ε) := by
    unfold s
    rw [← Real.rpow_mul_natCast hp'.le,← Real.rpow_add hp']
    congr 1
    push_cast
    ring
  have hp₃ : 4/s ≤ 4*a^(-1/4+ε) := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold s
    rw [← Real.rpow_neg hp'.le]
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  have h₄ : (1+s)^3 ≤ 8*s^3 := by
    refine (pow_le_pow_left₀ (by linarith) (by linarith : 1+s ≤ 2*s) 3).trans
      (le_of_eq (by ring))
  have h₅ : (d/a)*(1+s)^3 ≤ 8*H*a^(-1/4+ε) := by
    refine (mul_le_mul ht h₄ (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [← hp₂]
    ring
  linarith only [mul_le_mul_of_nonneg_right hp₁ hB,hp₃,h₅]

/-- A finite-radius analogue of eq:inverserate, written with a
power of the actual mean count. -/
theorem reciprocal_rate (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 1 ≤ a)
    (hd : 0 < d) (hda : d ≤ a) (hn : (n:ℝ)*d ≤ a)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) = a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n)
    (hε : 0 ≤ ε) (hp : 1 ≤ p) (hp' : p ≤ 2) (hpε : 2 - 4*ε ≤ p)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hm : d/a ≤ H*a^(-1+ε))
    (hi : mean β (fun P => (a/commonCount (box (R (n+1))) P)^p) ≤ B) :
    |2 * visitBubble β (R (n+1)) *
      mean β (fun P => 1/commonCount (box (R (n+1))) P) - 1| ≤
        ((B+16856*H+4)/2)*a^(-1/4+ε) := by
  have ha' := zero_lt_one.trans_le ha
  have hs := Real.rpow_pos_of_pos ha' ((1:ℝ)/4)
  exact (reciprocal_bound hβ hG ha' hd hda hs hn hR ht hstart h hp hp' hi).trans
    (reciprocal_powers ha hε hpε hH hB hm)

end
end IsingLattice.PalmEstimate
