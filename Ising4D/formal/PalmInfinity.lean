import Ising4D.formal.PalmFull

/-!
# The reciprocal at infinite radius

First compare every larger observation to the chosen finite one,
without changing the normalisation. Take the observation limit at a
fixed temperature. Only then change from the cutoff clock to the full
clock. The last theorem uses the spin bubble tail as the error input.
-/

namespace IsingLattice.PalmEstimate

open IsingCurrent Finset Filter
open scoped Classical Topology
noncomputable section

variable {β a d s p B H ε : ℝ} {U V n : ℕ} {R : ℕ → ℕ}

theorem reciprocal_change (hβ : 0 ≤ β) (hG : Summable (G β))
    (ha : 0 < a) (hs : 0 < s) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (ht : weightSum β (box U) = a)
    (hB : mean β (fun P => (a/commonCount (box U) P)^p) ≤ B) :
    |a * reciprocal β - a * mean β (fun P => 1/commonCount (box U) P)| ≤
      2*s^(1-p)*B + s^2*((fullClock β - a)/a) := by
  have ht' := ((reciprocal_tendsto hβ hG).const_mul a).sub_const
    (a*mean β (fun P => 1/commonCount (box U) P))
  apply le_of_tendsto ht'.abs
  filter_upwards [eventually_ge_atTop U] with V hV
  have h₁ (W : ℕ) (hW : U ≤ W) :
      |a*mean β (fun P => 1/commonCount (box W) P) - accum β a W s| ≤ s^(1-p)*B := by
    have h := primitive_reciprocal hβ hG ha hs hp hp' W
    have he : a*mean β (fun P => 1/commonCount (box W) P) =
        mean β (fun P => a/commonCount (box W) P) := by
      rw [← mean_const_mul]
      congr 1
      funext P
      ring
    rw [he]
    exact h.trans (mul_le_mul_of_nonneg_left
      ((moment_mono hβ hG ha (zero_le_one.trans hp) hW).trans hB) (by positivity))
  have h₂ := primitive_change hβ hG ha hs.le hV ht
  have h₃ := h₁ U le_rfl
  rw [abs_sub_comm] at h₃
  refine le_trans ((abs_sub_le _ (accum β a V s) _).trans (add_le_add (h₁ V hV)
    ((abs_sub_le _ (accum β a U s) _).trans (add_le_add h₂ h₃)))) (le_of_eq ?_)
  ring

private theorem normalization {a b x y t e : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 2*a) (h₁ : |a*x-a*y| ≤ t) (h₂ : |a/2*y-1| ≤ e) :
    |b/2*x-1| ≤ 2*e + t + (b-a)/a := by
  have hu : 0 ≤ b/a := div_nonneg (ha.le.trans hab) ha.le
  have hv : b/a ≤ 2 := (div_le_iff₀ ha).mpr hb
  have hw : |a/2*x-1| ≤ t/2+e := by
    rw [show a/2*x-1 = (a*x-a*y)/2+(a/2*y-1) by ring]
    refine (abs_add _ _).trans (add_le_add ?_ h₂)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right h₁ (by norm_num)
  rw [show b/2*x-1 = (b/a)*(a/2*x-1)+(b-a)/a by field_simp; ring]
  refine (abs_add _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hu,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) ha.le)]
  exact add_le_add ((mul_le_mul hv hw (abs_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))) le_rfl

theorem full_reciprocal_rate (hβ : 0 ≤ β) (hG : Summable (G β))
    (ha : 1 ≤ a) (hd : 0 < d) (hda : d ≤ a) (hn : (n:ℝ)*d ≤ a)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) = a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n)
    (hε : 0 ≤ ε) (hp : 1 ≤ p) (hp' : p ≤ 2) (hpε : 2 - 4*ε ≤ p)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hm : d/a ≤ H*a^(-1+ε))
    (hi : mean β (fun P => (a/commonCount (box (R (n+1))) P)^p) ≤ B)
    (hspin : 4*(infiniteBubble β - bubble (G β) (R (n+1))) ≤ a)
    (htail : 4*(infiniteBubble β - bubble (G β) (R (n+1)))/a ≤ H*a^(-1+ε)) :
    |2*fullVisitBubble β * reciprocal β - 1| ≤
      (3*B+16858*H+4)*a^(-1/4+ε) := by
  let s := a^((1:ℝ)/4)
  have ha' := zero_lt_one.trans_le ha
  have hs : 0 < s := Real.rpow_pos_of_pos ha' _
  have h₁ := reciprocal_change hβ hG ha' hs hp hp' ht hi
  have h₂ := reciprocal_rate hβ hG ha hd hda hn hR ht hstart h hε hp hp' hpε hH hB hm hi
  have he : 2*visitBubble β (R (n+1)) = a/2 := by
    rw [weightSum_box] at ht
    linarith
  rw [he] at h₂
  have hb := ht.ge.trans (clock_upper hβ hG (R (n+1)))
  have hc := clock_tail hβ hG (R (n+1))
  rw [ht] at hc
  have hx := normalization ha' hb (by linarith only [hc,hspin]) h₁ h₂
  rw [show 2*fullVisitBubble β = fullClock β/2 by unfold fullVisitBubble; ring]
  refine hx.trans ?_
  have hy := (div_le_div_of_nonneg_right hc ha'.le).trans htail
  have hy' := hy.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ha (by linarith : -1+ε ≤ -1/4+ε)) hH)
  have hs' : s^(1-p) ≤ a^(-1/4+ε) := by
    unfold s
    rw [← Real.rpow_mul ha'.le]
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  have ht' : s^2*((fullClock β-a)/a) ≤ H*a^(-1/4+ε) := by
    refine (mul_le_mul_of_nonneg_left hy (sq_nonneg _)).trans ?_
    rw [mul_left_comm,show s^2 * a^(-1+ε) = a^(-1/2+ε) by
      unfold s
      rw [← Real.rpow_mul_natCast ha'.le,← Real.rpow_add ha']
      congr 1
      push_cast
      ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha (by linarith)) hH
  linarith only [hy',ht',mul_le_mul_of_nonneg_right hs' hB]

def fullBand (β : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  mean β (fun P => palmExp s (fullCount P - commonCount (box r) P))

theorem full_band_change (hβ : 0 ≤ β) (hG : Summable (G β)) (hs : 0 ≤ s) (r U : ℕ) :
    |fullBand β r s - transform β (radialBand (min r U) U) s| ≤
      s*(fullClock β - weightSum β (box U)) := by
  have ht := (fullMean hβ hG).sub (common_mean hβ hG (box U))
  simp only [← mul_sub] at ht
  have hi : Integrable β (fun P => fullCount P - commonCount (box U) P) := ht.summable
  have he : mean β (fun P => fullCount P - commonCount (box U) P) =
      fullClock β - weightSum β (box U) := ht.tsum_eq
  rw [← he,← mean_const_mul]
  refine mean_abs_error hβ (integrable_unit hβ hG _
    (fun P => palmExp_bounds hs (sub_nonneg.mpr (commonCount_full P r))))
    (integrable_unit hβ hG _ (expTest_bounds hs _)) (hi.const_mul s) fun P => ?_
  let m := min r U
  have hmin := box_mono (min_le_right r U)
  let x := fullCount P - commonCount (box r) P
  let y := commonCount (box U) P - commonCount (box m) P
  have hy : 0 ≤ y := sub_nonneg.mpr (commonCount_mono hmin P)
  have hk : y ≤ x ∧ x-y ≤ fullCount P - commonCount (box U) P := by
    unfold x y m
    rcases le_total r U with h|h
    · rw [min_eq_left h]
      constructor <;> linarith [commonCount_full P U]
    · rw [min_eq_right h]
      constructor <;> linarith [commonCount_full P r,commonCount_mono (box_mono h) P]
  unfold expTest radialBand
  rw [commonCount_sdiff hmin]
  exact (palmExp_diff hs hy hk.1).trans (mul_le_mul_of_nonneg_left hk.2 hs)

theorem transform_lipschitz (hβ : 0 ≤ β) (hG : Summable (G β)) (A : Finset Site)
    {u : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) :
    |transform β A s - transform β A u| ≤ (u-s)*weightSum β A := by
  rw [abs_sub_comm,← mean_commonCount hβ hG,← mean_const_mul]
  refine mean_abs_error hβ (integrable_unit hβ hG _ (expTest_bounds (hs.trans hu) A))
    (integrable_unit hβ hG _ (expTest_bounds hs A))
    (Integrable.const_mul ((common_mean hβ hG A).summable) _) (fun P => ?_)
  have ht := palmExp_diff (x := u) (y := s) (commonCount_nonneg A P) hs hu
  simpa only [expTest,palmExp,mul_comm (commonCount A P)] using ht

/-- Covers arbitrary inner radii, even those beyond the finite
observation U. The latter are compared to the empty annulus. -/
theorem full_mesh_annular (hβ : 0 ≤ β) (hG : Summable (G β))
    (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a) (hs : 0 ≤ s) (hn : (n:ℝ)*d ≤ a)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) = a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n)
    (hout : ∀ i < n, CountTV β (R i) (R (i+1)) (R (n+1)) (d/a)) (r : ℕ) :
    |fullBand β r (s/fullClock β) - annulusCurve (clock β (fullClock β) r) s| ≤
      21100*(d/a)*(1+s)^4 + 12*s*((infiniteBubble β - bubble (G β) (R (n+1)))/fullClock β) := by
  let U := R (n+1)
  let b := fullClock β
  let w (r : ℕ) := weightSum β (box r)
  let m := min r U
  have hb : a ≤ b := ht.ge.trans (clock_upper hβ hG U)
  have hp := ha.trans_le hb
  have hw : w m ≤ a := (weightSum_mono β (box_mono (min_le_right _ _))).trans ht.le
  have hv : clock β a m ≤ 1 := (div_le_one ha).mpr hw
  have hr : clock β b r ≤ clock β a m := by
    rcases le_total r U with hg|hg
    · unfold m clock
      rw [min_eq_left hg]
      exact div_le_div_of_nonneg_left (weightSum_nonneg _ _) ha hb
    · unfold m clock
      rw [min_eq_right hg,show weightSum β (box U) = a from ht,div_self ha.ne']
      exact (div_le_one hp).mpr (clock_upper hβ hG r)
  have hg : clock β a m - clock β b r ≤ (b-a)/b := by
    have hl : clock β b m ≤ clock β b r := clock_mono β hp (min_le_left _ _)
    refine le_trans (sub_le_sub le_rfl hl) ?_
    change w m/a - w m/b ≤ (b-a)/b
    rw [show w m/a - w m/b = (w m/a)*((b-a)/b) by field_simp; ring]
    exact mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hb) hp.le) hv
  have h₁ := full_band_change hβ hG (div_nonneg hs hp.le) r U
  rw [show weightSum β (box U) = a from ht] at h₁
  have h₂ : |transform β (radialBand m U) (s/b) - transform β (radialBand m U) (s/a)| ≤
      s/b*(b-a) := by
    have hh := div_le_div_of_nonneg_left hs ha hb
    refine (transform_lipschitz hβ hG _ (div_nonneg hs hp.le) hh).trans ?_
    have ht' : weightSum β (radialBand m U) ≤ a :=
      (weightSum_mono β sdiff_subset).trans ht.le
    exact (mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hh)).trans
      (le_of_eq (by field_simp; ring))
  have h₃ := mesh_annulus hβ hG ha hd hda hs hn hR ht hstart h hout (min_le_right r U)
  have h₄ := (annulus_change (clock_nonneg β hp r) hr hv hs).trans (mul_le_mul_of_nonneg_left hg hs)
  have hc := clock_tail hβ hG U
  rw [show weightSum β (box U) = a from ht] at hc
  refine le_trans ((abs_sub_le _ (transform β (radialBand m U) (s/b)) _).trans
    (add_le_add h₁ ((abs_sub_le _ (transform β (radialBand m U) (s/a)) _).trans
      (add_le_add h₂ ((abs_sub_le _ (annulusCurve (clock β a m) s) _).trans
        (add_le_add h₃ h₄)))))) ?_
  have hk := mul_le_mul_of_nonneg_left hc (div_nonneg hs hp.le)
  simp only [b,U,div_eq_mul_inv] at hk ⊢
  linarith only [hk]

end
end IsingLattice.PalmEstimate
