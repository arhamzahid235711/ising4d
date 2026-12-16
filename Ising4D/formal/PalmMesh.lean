import Ising4D.formal.PalmStability

/-!
# A quantitative transform estimate along any admissible radii

Only the ratio t = d/a enters the error. The cap is t⁻² and the
one-arm applications have to yield a joint count variation at most
t⁴. No separation or Fourier estimate is hidden in the recurrence.
The first two radii of this sequence may be the first and second
positive clock thresholds of the paper.
-/

namespace IsingLattice.PalmEstimate

noncomputable section

variable {β a d s e t : ℝ} {L r U : ℕ}

theorem CountTV.weaken {δ η : ℝ} (h : CountTV β L r U δ) (he : δ ≤ η) :
    CountTV β L r U η := fun _ hf => (h _ hf).trans he

private theorem budget {b : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hb : b ≤ t^2) :
    2*b + t^4 + (1/t^2)*t^4 + 288/(1/t^2) + 1808*t^2 ≤ 2100*t^2 := by
  have he : (1/t^2)*t^4 = t^2 := by field_simp; ring
  have hd : 288/(1/t^2) = 288*t^2 := by field_simp
  have hu : t^4 ≤ t^2 := by
    rw [show (4:ℕ)=2+2 from rfl,pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ ht.le ht')
  rw [he,hd]
  linarith only [hu,hb]

theorem cost_mesh (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a)
    (h : weightSum β (bandStrip L r U) ≤ a*(d/a)^2) :
    cost β a ((d/a)^4) (1/(d/a)^2) d L r U ≤ 2100*(d/a)^2 := by
  exact budget (div_pos hd ha) ((div_le_one ha).mpr hda)
    ((div_le_iff₀ ha).mpr (by rw [mul_comm]; exact h))

theorem clock_increment (β : ℝ) (ha : 0 < a) (hr : r ≤ U)
    (h₂ : weightSum β (radialBand r U) ≤ 2*d) :
    clock β a U - clock β a r ≤ 2*(d/a) := by
  rw [clock_jump β a hr,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h₂ ha.le

theorem Stable.mesh_next (h : Stable β a r s e) (he : 0 ≤ e)
    (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a)
    (hs : 0 ≤ s) (hsmall : 2*(d/a)*s ≤ 1)
    (hl : L ≤ r) (hr : r ≤ U) (hat : weightSum β (box U) ≤ a)
    (hm : CountTV β L r U ((d/a)^4))
    (hb : weightSum β (bandStrip L r U) ≤ a*(d/a)^2)
    (hD : weightSum β (radialBand U (2*U)) ≤ d)
    (h₁ : weightSum β (radialBand L r) ≤ 2*d)
    (h₂ : weightSum β (radialBand r U) ≤ 2*d) :
    Stable β a U s (e+2104*(d/a)^2) := by
  have hu := clock_increment β ha hr h₂
  have hg := (mul_le_mul_of_nonneg_right hu hs).trans hsmall
  have he' := h.next he hβ hG ha hs hl hr hm (show 0 < 1/(d/a)^2 by positivity)
    hat hda hD h₁ h₂ hg
  refine he'.mono ha hs ?_
  linarith only [cost_mesh ha hd hda hb,
    pow_le_pow_left₀ (sub_nonneg.mpr (clock_mono β ha hr)) hu 2]

/-- Quantitative premises at the indicated triples of consecutive
radii. Monotonicity is kept separate, as is the observation horizon. -/
def Mesh (β a d : ℝ) (R : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n,
    CountTV β (R i) (R (i+1)) (R (i+2)) ((d/a)^4) ∧
    weightSum β (bandStrip (R i) (R (i+1)) (R (i+2))) ≤ a*(d/a)^2 ∧
    weightSum β (radialBand (R (i+2)) (2*R (i+2))) ≤ d ∧
    weightSum β (radialBand (R i) (R (i+1))) ≤ 2*d ∧
    weightSum β (radialBand (R (i+1)) (R (i+2))) ≤ 2*d

variable {R : ℕ → ℕ} {n i : ℕ}

theorem stable_mesh (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hd : 0 < d) (hda : d ≤ a) (hs : 0 ≤ s) (hsmall : 2*(d/a)*s ≤ 1)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) ≤ a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n) (hi : i ≤ n) :
    Stable β a (R (i+1)) s (3*(d/a) + i*(2104*(d/a)^2)) := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    refine (stable_initial hβ hG ha hs _).mono ha hs ?_
    rw [clock,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hstart ha.le
  | succ i ih =>
    have hu := ih (by omega)
    have hv : weightSum β (box (R (i+2))) ≤ a :=
      (weightSum_mono β (box_mono (hR (by omega : i+2 ≤ n+1)))).trans ht
    obtain ⟨hm,hb,hD,h₁,h₂⟩ := h i (by omega)
    have hk := hu.mesh_next (by positivity) hβ hG ha hd hda hs hsmall
      (hR (Nat.le_succ i)) (hR (Nat.le_succ (i+1))) hv hm hb hD h₁ h₂
    rw [Nat.cast_succ,add_mul (i:ℝ) 1,one_mul,← add_assoc]
    exact hk

private theorem budget_final (ht : 0 < t) (hi : (i:ℝ)*t ≤ 1) :
    5*(3*t+i*(2104*t^2)) ≤ 10535*t := by
  linarith only [mul_le_mul_of_nonneg_right hi ht.le]

private theorem trivial_large {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (ht : 0 < t) (h : 1 < 2*t*s) : |x-y| ≤ 10535*t*(1+s)^2 := by
  have hu : 2*s ≤ (1+s)^2 := by nlinarith [sq_nonneg s]
  have hv : 1 ≤ t*(1+s)^2 := by
    linarith only [h,mul_le_mul_of_nonneg_left hu ht.le]
  exact le_trans (b := 1) (abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)
    (by linarith only [hv])

/-- The entire family of prefixes is controlled for every s ≥ 0. -/
theorem mesh_transform (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hd : 0 < d) (hda : d ≤ a) (hs : 0 ≤ s) (hn : (n:ℝ)*d ≤ a)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) ≤ a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n) (hi : i ≤ n) :
    |scaled β a (R (i+1)) s - curveP (clock β a (R (i+1))) s| ≤
      10535*(d/a)*(1+s)^2 := by
  have hv := div_pos hd ha
  by_cases hu : 2*(d/a)*s ≤ 1
  · have hx := stable_mesh hβ hG ha hd hda hs hu hR ht hstart h hi
    have hb : clock β a (R (i+1)) ≤ 1 :=
      (div_le_one ha).mpr ((weightSum_mono β
        (box_mono (hR (Nat.succ_le_succ hi)))).trans ht)
    have hg : (i:ℝ)*(d/a) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one ha]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ n) hd.le).trans hn
    exact (hx.bound ha hs (by positivity) hb).trans
      (mul_le_mul_of_nonneg_right (budget_final hv hg) (sq_nonneg _))
  · exact trivial_large (transform_bounds hβ hG (div_nonneg hs ha.le) _)
      (curveP_bounds (clock_nonneg β ha _) hs) hv (lt_of_not_ge hu)

/-- At the last radius choose a to be the actual mean common count. -/
theorem mesh_endpoint (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hd : 0 < d) (hda : d ≤ a) (hs : 0 ≤ s) (hn : (n:ℝ)*d ≤ a)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) = a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n) :
    |transform β (box (R (n+1))) (s/a) - 1/(1+s/2)^2| ≤
      10535*(d/a)*(1+s)^2 := by
  have he := mesh_transform hβ hG ha hd hda hs hn hR ht.le hstart h le_rfl
  simpa only [scaled,curveP,clock,ht,div_self ha.ne',denom,one_mul] using he

end
end IsingLattice.PalmEstimate
