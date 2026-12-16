import Ising4D.formal.PalmMesh

/-!
# The annular transform from separated counts

For compact Laplace parameters we can divide by the deterministic
reference curve. There is no lower bound assumption on a random or
conditional denominator. A first moment comparison handles points
between clock thresholds.
-/

namespace IsingLattice.PalmEstimate

open IsingCurrent Finset
open scoped Classical
noncomputable section

variable {β a d s v w t δ : ℝ} {L r U : ℕ}

def annulusCurve (v s : ℝ) : ℝ := (denom v s / denom 1 s)^2

theorem annulus_zero (s : ℝ) : annulusCurve 0 s = curveP 1 s := by
  simp [annulusCurve,curveP,denom,div_pow]

theorem annulus_change (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ 1) (hs : 0 ≤ s) :
    |annulusCurve w s - annulusCurve v s| ≤ s*(w-v) := by
  have hd := denom_pos zero_le_one hs
  have hv' := denom_pos hv hs
  have hw' := denom_pos (hv.trans hvw) hs
  have he : annulusCurve w s - annulusCurve v s =
      s*(w-v) * ((denom v s + denom w s) / 2) / (denom 1 s)^2 := by
    unfold annulusCurve
    field_simp
    unfold denom
    ring
  have hq : (denom v s + denom w s) / 2 ≤ (denom 1 s)^2 := by
    have hD := denom_lower zero_le_one hs
    refine le_trans (b := denom 1 s) ?_ (by nlinarith)
    unfold denom
    linarith [mul_le_mul_of_nonneg_right (hvw.trans hw) hs,mul_le_mul_of_nonneg_right hw hs]
  have hp := mul_nonneg hs (sub_nonneg.mpr hvw)
  rw [he,abs_of_nonneg (by positivity),div_le_iff₀ (pow_pos hd 2)]
  exact mul_le_mul_of_nonneg_left hq hp

/-- Deterministic division loses at most (1+s)². -/
theorem annulus_divide {z e : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (hs : 0 ≤ s)
    (he : |curveP v s * z - curveP 1 s| ≤ e) :
    |z - annulusCurve v s| ≤ e * (1+s)^2 := by
  have hd := denom_pos zero_le_one hs
  have ht := denom_pos hv hs
  have hk : denom v s ≤ 1+s := by
    unfold denom
    linarith [mul_le_mul_of_nonneg_right hv' hs]
  have hu := (abs_nonneg _).trans he
  rw [show z-annulusCurve v s = (curveP v s*z-curveP 1 s)*(denom v s)^2 by
    unfold annulusCurve curveP
    field_simp
    ring,abs_mul,abs_of_nonneg (sq_nonneg (denom v s))]
  exact mul_le_mul he (pow_le_pow_left₀ ht.le hk 2) (sq_nonneg _) hu

private theorem triangle {x y z p q : ℝ} (h : |x-y| ≤ p) (k : |y-z| ≤ q) :
    |x-z| ≤ p+q := (abs_sub_le x y z).trans (add_le_add h k)

theorem transform_factor (hβ : 0 ≤ β) (hG : Summable (G β)) (hs : 0 ≤ s)
    (hl : L ≤ r) (hr : r ≤ U) (hm : CountTV β L r U δ) :
    |transform β (box r) s * transform β (radialBand r U) s - transform β (box U) s| ≤
      2*s*weightSum β (radialBand L r)+δ := by
  let A := radialBand r U
  let g (P : PalmPair) := expTest (box L) s P * expTest A s P
  have hF (x : ℝ) (hx : 0 ≤ x) : |palmExp s x| ≤ 1 :=
    (abs_of_nonneg (palmExp_bounds hs hx).1).trans_le (palmExp_bounds hs hx).2
  have h₁ : |transform β (box r) s * transform β A s -
      transform β (box L) s * transform β A s| ≤
      s*weightSum β (radialBand L r) := by
    have he := transform_bounds hβ hG hs A
    rw [← sub_mul,abs_mul,abs_of_nonneg he.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) he.2).trans
      (transform_increment hβ hG hs (box_mono hl))
  have h₂ : |transform β (box L) s * transform β A s - mean β g| ≤ δ := by
    rw [abs_sub_comm]
    exact count_covariance hβ hG hm (palmExp s) (palmExp s) hF hF
  have hg : Integrable β g := by
    refine integrable_unit hβ hG g fun P => ?_
    have h := expTest_bounds hs (box L) P
    have k := expTest_bounds hs A P
    exact ⟨mul_nonneg h.1 k.1,mul_le_one₀ h.2 k.1 k.2⟩
  have h₃ : |mean β g - transform β (box U) s| ≤ s*weightSum β (radialBand L r) := by
    rw [← mean_commonCount hβ hG,← mean_const_mul]
    refine mean_abs_error hβ hg (integrable_unit hβ hG _ (expTest_bounds hs _))
      (Integrable.const_mul ((common_mean hβ hG _).summable) s) fun P => ?_
    have hfac : expTest (box U) s P = expTest (box r) s P * expTest A s P := by
      unfold expTest palmExp A radialBand
      rw [commonCount_sdiff (box_mono hr),← Real.exp_add]
      congr 1
      ring
    have ht := expTest_bounds hs A P
    unfold g
    rw [hfac,← sub_mul,abs_mul,abs_of_nonneg ht.1,abs_sub_comm]
    refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ht.2) ?_
    rw [radialBand,commonCount_sdiff (box_mono hl)]
    exact palmExp_diff hs (commonCount_nonneg _ _) (commonCount_mono (box_mono hl) _)
  exact (triangle h₁ (triangle h₂ h₃)).trans (le_of_eq (by ring))

theorem annulus_prefix (hβ : 0 ≤ β) (hG : Summable (G β))
    (ha : 0 < a) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hl : L ≤ r) (hr : r ≤ U) (hv : clock β a r ≤ 1)
    (hg : weightSum β (radialBand L r) ≤ 2*t*a) (hm : CountTV β L r U t)
    (hp : |scaled β a r s - curveP (clock β a r) s| ≤ 10535*t*(1+s)^2)
    (hu : |scaled β a U s - curveP 1 s| ≤ 10535*t*(1+s)^2) :
    |transform β (radialBand r U) (s/a) - annulusCurve (clock β a r) s| ≤
      21075*t*(1+s)^4 := by
  let z := transform β (radialBand r U) (s/a)
  have hdiv := div_nonneg hs ha.le
  have hz : 0 ≤ z ∧ z ≤ 1 := transform_bounds hβ hG hdiv _
  have h₁ : |curveP (clock β a r) s * z - scaled β a r s * z| ≤ 10535*t*(1+s)^2 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hz.1,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz.2).trans hp
  have h₂ : |scaled β a r s * z - scaled β a U s| ≤ 5*t*(1+s)^2 := by
    refine le_trans (transform_factor hβ hG hdiv hl hr hm) ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hg
      (show 0 ≤ 2*(s/a) by positivity)) le_rfl) ?_
    rw [show 2*(s/a)*(2*t*a) = 4*s*t by field_simp; ring]
    linarith only [mul_le_mul_of_nonneg_left
      (show 4*s + 1 ≤ 5*(1+s)^2 by nlinarith [sq_nonneg s]) ht]
  have he := triangle h₁ (triangle h₂ hu)
  exact (annulus_divide (clock_nonneg β ha r) hv hs he).trans (le_of_eq (by ring))

theorem annulus_initial (hβ : 0 ≤ β) (hG : Summable (G β))
    (ha : 0 < a) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : r ≤ U)
    (hv : clock β a r ≤ 1) (hg : clock β a r ≤ 3*t)
    (hu : |scaled β a U s - curveP 1 s| ≤ 10535*t*(1+s)^2) :
    |transform β (radialBand r U) (s/a) - annulusCurve (clock β a r) s| ≤
      21100*t*(1+s)^4 := by
  have h₁ : |transform β (radialBand r U) (s/a) - scaled β a U s| ≤ s*(3*t) := by
    rw [abs_sub_comm]
    refine le_trans (transform_increment hβ hG (div_nonneg hs ha.le) sdiff_subset) ?_
    have he : box U \ (box U \ box r) = box r := by
      ext x
      have h := fun hx => box_mono hr (a := x) hx
      simp only [mem_sdiff]
      exact ⟨fun h' => not_not.mp (fun h₀ => h'.2 ⟨h'.1,h₀⟩),
        fun h' => ⟨h h',fun h₀ => h₀.2 h'⟩⟩
    rw [radialBand,he]
    have hh := mul_le_mul_of_nonneg_left hg hs
    unfold clock at hh
    exact le_trans (le_of_eq (by ring)) hh
  have h₂ : |curveP 1 s - annulusCurve (clock β a r) s| ≤ s*(3*t) := by
    rw [← annulus_zero,abs_sub_comm]
    have hl := annulus_change le_rfl (clock_nonneg β ha r) hv hs
    rw [sub_zero] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hg hs)
  refine le_trans (triangle h₁ (triangle hu h₂)) ?_
  have h₃ : s ≤ (1+s)^2 := by nlinarith [sq_nonneg s]
  have h₄ : (1+s)^2 ≤ (1+s)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h₃ ht,mul_le_mul_of_nonneg_left h₄ ht,
    mul_nonneg ht (sq_nonneg (1+s))]

theorem annulus_shift (hβ : 0 ≤ β) (hG : Summable (G β))
    (ha : 0 < a) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hl : L ≤ r) (hr : r ≤ U) (hv : clock β a r ≤ 1)
    (hg : clock β a r - clock β a L ≤ 2*t)
    (hp : |transform β (radialBand L U) (s/a) - annulusCurve (clock β a L) s| ≤
      21075*t*(1+s)^4) :
    |transform β (radialBand r U) (s/a) - annulusCurve (clock β a r) s| ≤
      21100*t*(1+s)^4 := by
  have hsub : radialBand r U ⊆ radialBand L U := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (box_mono hl h)⟩
  have hd : radialBand L U \ radialBand r U = radialBand L r := by
    ext x
    have hh : x ∈ box r → x ∈ box U := fun h => box_mono hr h
    simp only [radialBand,mem_sdiff]
    exact ⟨fun h' => ⟨not_not.mp (fun h₀ => h'.2 ⟨h'.1.1,h₀⟩),h'.1.2⟩,
      fun h' => ⟨⟨hh h'.1,h'.2⟩,fun h₀ => h₀.2 h'.1⟩⟩
  have h₁ := transform_increment hβ hG (div_nonneg hs ha.le) hsub
  rw [hd,abs_sub_comm, div_mul_eq_mul_div,mul_div_assoc,← clock_jump β a hl] at h₁
  have h₂ := annulus_change (clock_nonneg β ha L) (clock_mono β ha hl) hv hs
  rw [abs_sub_comm] at h₂
  have hm := mul_le_mul_of_nonneg_left hg hs
  refine le_trans (triangle (h₁.trans hm) (triangle hp (h₂.trans hm))) ?_
  have hu : s ≤ (1+s)^4 :=
    (show s ≤ 1+s by linarith).trans (le_self_pow₀ (by linarith) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left hu ht,mul_nonneg hs ht]

variable {R : ℕ → ℕ} {n : ℕ}

theorem radius_bracket (h₁ : R 1 < r) (hr : r ≤ R (n+1)) :
    ∃ i < n, R (i+1) ≤ r ∧ r ≤ R (i+2) := by
  induction n with
  | zero => exact False.elim (not_le.mpr h₁ hr)
  | succ n ih =>
    by_cases h : r ≤ R (n+1)
    · obtain ⟨i,hi,hg⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt hi,hg⟩
    · exact ⟨n,Nat.lt_succ_self _,(lt_of_not_ge h).le,hr⟩

/-- All inner radii, including a possibly empty annulus. Whole-outer
mixing is required only at the finitely many threshold points. -/
theorem mesh_annulus (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hd : 0 < d) (hda : d ≤ a) (hs : 0 ≤ s) (hn : (n:ℝ)*d ≤ a)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) = a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n)
    (hout : ∀ i < n, CountTV β (R i) (R (i+1)) (R (n+1)) (d/a)) (hr : r ≤ R (n+1)) :
    |transform β (radialBand r (R (n+1))) (s/a) - annulusCurve (clock β a r) s| ≤
      21100*(d/a)*(1+s)^4 := by
  have hv : clock β a r ≤ 1 :=
    (div_le_one ha).mpr ((weightSum_mono β (box_mono hr)).trans ht.le)
  have hu := mesh_transform hβ hG ha hd hda hs hn hR ht.le hstart h le_rfl
  rw [show clock β a (R (n+1)) = 1 by rw [clock,ht,div_self ha.ne']] at hu
  have hne := div_nonneg hd.le ha.le
  by_cases hsml : r ≤ R 1
  · refine annulus_initial hβ hG ha hs hne hr hv ?_ hu
    rw [clock,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((weightSum_mono β (box_mono hsml)).trans hstart) ha.le
  obtain ⟨i,hi,h₁,h₂⟩ := radius_bracket (lt_of_not_ge hsml) hr
  obtain ⟨_,_,_,hg,hg'⟩ := h i hi
  have hp := mesh_transform hβ hG ha hd hda hs hn hR ht.le hstart h hi.le
  refine annulus_shift hβ hG ha hs hne h₁ hr hv ?_
    (annulus_prefix hβ hG ha hs hne (hR (Nat.le_succ i)) (h₁.trans hr)
      ((clock_mono β ha h₁).trans hv) ?_ (hout i hi) hp hu)
  · exact (sub_le_sub (clock_mono β ha h₂) le_rfl).trans
      (clock_increment β ha (hR (Nat.le_succ (i+1))) hg')
  · rw [mul_assoc,div_mul_cancel₀ d ha.ne']
    exact hg

/-- Eq:annular in the paper's convention with 2·visitBubble in the
transform normalisation. The reference ratio uses the visit bubble
at the two actual cutoffs. -/
theorem mesh_annular_visits (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hd : 0 < d) (hda : d ≤ a) (hs : 0 ≤ s) (hn : (n:ℝ)*d ≤ a)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) = a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n)
    (hout : ∀ i < n, CountTV β (R i) (R (i+1)) (R (n+1)) (d/a)) (hr : r ≤ R (n+1)) :
    |transform β (radialBand r (R (n+1))) (s/(2*visitBubble β (R (n+1)))) -
      ((1+s*visitBubble β r/visitBubble β (R (n+1)))/(1+s))^2| ≤
      21100*(d/a)*(1+2*s)^4 := by
  have he := mesh_annulus hβ hG ha hd hda (show 0 ≤ 2*s by positivity) hn
    hR ht hstart h hout hr
  have hv : 4 * visitBubble β (R (n+1)) = a := by rw [← weightSum_box,ht]
  have hu : 0 < visitBubble β (R (n+1)) := by linarith
  have hx : (2*s)/a = s/(2*visitBubble β (R (n+1))) := by
    rw [← hv]
    field_simp
    ring
  have hy : annulusCurve (clock β a r) (2*s) =
      ((1+s*visitBubble β r/visitBubble β (R (n+1)))/(1+s))^2 := by
    rw [annulusCurve,clock,weightSum_box,← hv]
    unfold denom
    congr 2
    · field_simp
      ring
    · ring
  rwa [hx,hy] at he

end
end IsingLattice.PalmEstimate
