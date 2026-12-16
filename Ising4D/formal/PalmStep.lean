import Ising4D.formal.PalmEstimate

/-!
# Explicit one-step Laplace estimates under a count mixing hypothesis

The count mixing premise concerns arbitrary bounded functions of the
two counts. It is applied to bounded tests only. A cap M contributes
an error proportional to M times the mixing error, and the two tails
on removing the cap are controlled by the proved second moment.
-/

namespace IsingLattice.PalmEstimate

open Finset IsingCurrent.Palm
open scoped Classical
noncomputable section

variable {β s δ M : ℝ} {L r U : ℕ}

/-- Eq:laplaceTV, with the full variation norm, for the two specified
counts. The independent law uses two separate draws of a Palm pair. -/
def CountTV (β : ℝ) (L r U : ℕ) (δ : ℝ) : Prop :=
  ∀ F : ℝ → ℝ → ℝ, (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |F x y| ≤ 1) →
    |mean β (fun P => F (commonCount (box L) P) (commonCount (radialBand r U) P)) -
     ∑' Q : PalmPair × PalmPair, commonLaw β 0 Q.1 * commonLaw β 0 Q.2 *
       F (commonCount (box L) Q.1) (commonCount (radialBand r U) Q.2)| ≤ δ

theorem count_covariance (hβ : 0 ≤ β) (hG : Summable (G β)) (hm : CountTV β L r U δ)
    (f g : ℝ → ℝ) (hf : ∀ x : ℝ, 0 ≤ x → |f x| ≤ 1)
    (hg : ∀ x : ℝ, 0 ≤ x → |g x| ≤ 1) :
    |mean β (fun P => f (commonCount (box L) P) * g (commonCount (radialBand r U) P)) -
      mean β (fun P => f (commonCount (box L) P)) *
      mean β (fun P => g (commonCount (radialBand r U) P))| ≤ δ := by
  have ht := hm (fun x y => f x * g y) (fun x y hx hy => by
    rw [abs_mul]
    exact mul_le_one₀ (hf x hx) (abs_nonneg _) (hg y hy))
  have ha := integrable_bounded hβ hG (fun P => f (commonCount (box L) P))
    (fun P => hf _ (commonCount_nonneg _ P))
  have hb := integrable_bounded hβ hG (fun P => g (commonCount (radialBand r U) P))
    (fun P => hg _ (commonCount_nonneg _ P))
  rw [← (IsingCurrent.hasSum_real_mul ha.hasSum hb.hasSum).tsum_eq]
  refine le_trans (le_of_eq ?_) ht
  congr 2
  exact tsum_congr fun P => mul_mul_mul_comm _ _ _ _

private theorem abs_chain {a b c d x y z : ℝ} (h₁ : |a-b| ≤ x) (h₂ : |b-c| ≤ y)
    (h₃ : |c-d| ≤ z) : |a-d| ≤ x+y+z := by
  exact (abs_sub_le a c d).trans (add_le_add
    ((abs_sub_le a b c).trans (add_le_add h₁ h₂)) h₃)

private theorem exp_abs_le (hs : 0 ≤ s) (x : ℝ) (hx : 0 ≤ x) : |palmExp s x| ≤ 1 :=
  (abs_of_nonneg (palmExp_bounds hs hx).1).trans_le (palmExp_bounds hs hx).2

theorem mean_exp_complement (hβ : 0 ≤ β) (hG : Summable (G β)) (hs : 0 ≤ s)
    (A : Finset Site) :
    mean β (fun P => 1 - expTest A s P) = 1 - transform β A s := by
  have ht := (commonLaw_mass hβ hG 0).sub
    (integrable_unit hβ hG _ (expTest_bounds hs A)).hasSum
  simpa only [mean,mul_sub,mul_one] using ht.tsum_eq

/-- Eq:laplacedifference, with s here equal to the paper's parameter
divided by the final clock. The last term is the product of the two
mean increments, times s squared. -/
theorem laplace_difference (hβ : 0 ≤ β) (hG : Summable (G β)) (hl : L ≤ r) (hr : r ≤ U)
    (hs : 0 ≤ s) (hm : CountTV β L r U δ) :
    |transform β (box r) s - transform β (box U) s -
       transform β (box r) s * (1 - transform β (radialBand r U) s)| ≤
      s * weightSum β (bandStrip L r U) +
        s^2 * (36 * (bubble (G β) (2*U) - bubble (G β) L) ^ 2) + δ +
        s^2 * (weightSum β (radialBand L r) * weightSum β (radialBand r U)) := by
  have hp : ∀ x : ℝ, 0 ≤ x → |1 - palmExp s x| ≤ 1 := by
    intro x hx
    obtain ⟨ha,hb⟩ := palmExp_bounds hs hx
    rw [abs_of_nonneg (sub_nonneg.mpr hb)]
    exact sub_le_self _ ha
  have hc := count_covariance hβ hG hm _ _ (exp_abs_le hs) hp
  change |mean β (fun P => expTest (box L) s P * (1 - expTest (radialBand r U) s P)) -
    transform β (box L) s * mean β (fun P => 1 - expTest (radialBand r U) s P)| ≤ δ at hc
  rw [mean_exp_complement hβ hG hs] at hc
  refine abs_chain (averaged_adjacent hβ hG hl hr hs) hc ?_
  have hz := sub_nonneg.mpr (transform_bounds hβ hG hs (radialBand r U)).2
  rw [← sub_mul,abs_mul,abs_of_nonneg hz,abs_sub_comm]
  refine le_trans (mul_le_mul (transform_increment hβ hG hs (box_mono hl))
    (one_sub_transform hβ hG hs (radialBand r U)) hz
    (mul_nonneg hs (weightSum_nonneg _ _))) (le_of_eq ?_)
  unfold radialBand
  ring

/-- A bounded test of the new count. -/
def capped (M x : ℝ) : ℝ := min x M / M

theorem capped_bounds (hM : 0 < M) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ capped M x ∧ capped M x ≤ 1 :=
  ⟨div_nonneg (le_min hx hM.le) hM.le,(div_le_one hM).mpr (min_le_right _ _)⟩

theorem cap_error (hM : 0 < M) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |x - M * capped M x| ≤ (1/M) * y^2 := by
  rw [capped,mul_div_cancel₀ _ hM.ne']
  by_cases h : x ≤ M
  · rw [min_eq_left h, sub_self, abs_zero]
    positivity
  · rw [min_eq_right (le_of_not_ge h),abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)),
      one_div,← div_eq_inv_mul,le_div_iff₀ hM]
    refine le_trans ?_ (pow_le_pow_left₀ hx hxy 2)
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hx, sq_nonneg M]

theorem integrable_box_square (hβ : 0 ≤ β) (hG : Summable (G β)) (U : ℕ) :
    Integrable β (fun P => commonCount (box U) P ^ 2) := by
  simp_rw [commonCount_sq]
  exact (common_pairs_sum hβ hG _).summable

/-- Removing the cap with any multiplier in [0,1] costs one raw
second moment divided by M. No moment under a conditioned law occurs. -/
theorem mean_cap_error (hβ : 0 ≤ β) (hG : Summable (G β)) (hM : 0 < M)
    {A : Finset Site} (ha : A ⊆ box U) (f : PalmPair → ℝ)
    (hf : ∀ P, 0 ≤ f P ∧ f P ≤ 1) :
    |mean β (fun P => commonCount A P * f P) -
     M * mean β (fun P => f P * capped M (commonCount A P))| ≤
      (1/M) * (36 * bubble (G β) (2*U) ^ 2) := by
  have hi : Integrable β (fun P => commonCount A P * f P) :=
    integrable_count hβ hG A _ fun P =>
      ⟨mul_nonneg (commonCount_nonneg _ _) (hf P).1,
        mul_le_of_le_one_right (commonCount_nonneg _ _) (hf P).2⟩
  have hj : Integrable β (fun P => f P * capped M (commonCount A P)) :=
    integrable_unit hβ hG _ fun P => by
      obtain ⟨hc,hc'⟩ := capped_bounds hM (commonCount_nonneg A P)
      exact ⟨mul_nonneg (hf P).1 hc,mul_le_one₀ (hf P).2 hc hc'⟩
  rw [← mean_const_mul]
  refine le_trans (mean_abs_error hβ hi (hj.const_mul M)
    ((integrable_box_square hβ hG U).const_mul (1/M)) ?_) ?_
  · intro P
    rw [mul_left_comm M,mul_comm (commonCount A P),← mul_sub,abs_mul,
      abs_of_nonneg (hf P).1]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hf P).2)
      (cap_error hM (commonCount_nonneg _ _) (commonCount_mono ha P))
  · rw [mean_const_mul]
    exact mul_le_mul_of_nonneg_left (common_second_moment hβ hG U)
      (div_nonneg zero_le_one hM.le)

theorem mean_cap_single (hβ : 0 ≤ β) (hG : Summable (G β)) (hM : 0 < M)
    {A : Finset Site} (ha : A ⊆ box U) :
    |weightSum β A - M * mean β (fun P => capped M (commonCount A P))| ≤
      (1/M) * (36 * bubble (G β) (2*U) ^ 2) := by
  simpa only [one_mul,mul_one,mean_commonCount hβ hG] using
    mean_cap_error hβ hG hM ha (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)

/-- Decoupling the unbounded count via a bounded product test. -/
theorem marker_covariance (hβ : 0 ≤ β) (hG : Summable (G β)) (hM : 0 < M)
    (hs : 0 ≤ s) (hm : CountTV β L r U δ) :
    |mean β (fun P => commonCount (radialBand r U) P * expTest (box L) s P) -
      weightSum β (radialBand r U) * transform β (box L) s| ≤
      M*δ + (2/M) * (36 * bubble (G β) (2*U) ^ 2) := by
  have ha : radialBand r U ⊆ box U := sdiff_subset
  have hc := count_covariance hβ hG hm (palmExp s) (capped M) (exp_abs_le hs)
    (fun _ hx => (abs_of_nonneg (capped_bounds hM hx).1).trans_le (capped_bounds hM hx).2)
  have hb := mul_le_mul_of_nonneg_left hc hM.le
  rw [← abs_of_nonneg hM.le,← abs_mul,mul_sub,abs_of_pos hM] at hb
  have ht := mean_cap_single hβ hG hM ha
  have hf := transform_bounds hβ hG hs (box L)
  have hp : |M * (transform β (box L) s * mean β (fun P => capped M (commonCount (radialBand r U) P))) -
      weightSum β (radialBand r U) * transform β (box L) s| ≤
      (1/M) * (36 * bubble (G β) (2*U) ^ 2) := by
    rw [mul_left_comm M,mul_comm (weightSum β _),← mul_sub,abs_mul,abs_of_nonneg hf.1,
      abs_sub_comm]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hf.2) ht
  refine le_trans (abs_chain (mean_cap_error hβ hG hM ha _ (expTest_bounds hs (box L)))
    hb hp) (le_of_eq ?_)
  ring

/-- Eq:laplacemarker before division by the clock. Each cap error
uses the original second moment. The last product of increments
comes from changing the comparison transform from scale L to r. -/
theorem laplace_marker (hβ : 0 ≤ β) (hG : Summable (G β)) (hl : L ≤ r) (hr : r ≤ U)
    (hs : 0 ≤ s) (hM : 0 < M) (hm : CountTV β L r U δ) :
    |mean β (fun P => commonCount (radialBand r U) P * expTest (radialBand r U) s P) -
       weightSum β (radialBand r U) * transform β (box r) s| ≤
      weightSum β (bandStrip L r U) +
        s * (36 * (bubble (G β) (2*U) - bubble (G β) L) ^ 2) +
        (M*δ + (2/M) * (36 * bubble (G β) (2*U) ^ 2)) +
        s * (weightSum β (radialBand L r) * weightSum β (radialBand r U)) := by
  refine abs_chain (averaged_marker hβ hG hl hr hs) (marker_covariance hβ hG hM hs hm) ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (weightSum_nonneg _ _),abs_sub_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (transform_increment hβ hG hs (box_mono hl))
    (weightSum_nonneg _ _)) (le_of_eq ?_)
  unfold radialBand
  ring

theorem bubble_le_clock (hβ : 0 ≤ β) (hG : Summable (G β)) (U : ℕ) :
    bubble (G β) U ≤ weightSum β (box U) := by
  exact sum_le_sum fun p _ => pow_le_pow_left₀ (G_nonneg hβ p)
    (IsingLattice.visit_bounds hβ hG p).1 2

theorem time_increment (hβ : 0 ≤ β) (hG : Summable (G β)) (hr : r ≤ U) :
    bubble (G β) U - bubble (G β) r ≤ weightSum β (radialBand r U) := by
  rw [weightSum_band hr]
  exact (visitBubble_increments hβ hG hr).1

/-- Bubble costs on the adaptive mesh. The two adjacent visit increments
are at most 2d and a single doubling at U costs at most d. -/
theorem clock_costs (hβ : 0 ≤ β) (hG : Summable (G β)) (hl : L ≤ r) (hr : r ≤ U)
    {a d : ℝ} (ha : weightSum β (box U) ≤ a) (hda : d ≤ a)
    (hd : weightSum β (radialBand U (2*U)) ≤ d)
    (h₁ : weightSum β (radialBand L r) ≤ 2*d)
    (h₂ : weightSum β (radialBand r U) ≤ 2*d) :
    bubble (G β) (2*U) ≤ 2*a ∧ bubble (G β) (2*U) - bubble (G β) L ≤ 5*d := by
  have hu := (time_increment hβ hG (show U ≤ 2*U by omega)).trans hd
  constructor
  · linarith only [hu,(bubble_le_clock hβ hG U).trans ha,hda]
  · linarith only [hu,(time_increment hβ hG hl).trans h₁,(time_increment hβ hG hr).trans h₂]

/-- Both errors with the Laplace parameter u divided by the clock a.
The cap on Z/a is M, so the cap on the raw count is aM. The constants
904 and 288 come from the two explicit moment bounds, with orientated
pairs and all coincidences retained. -/
theorem normalized_step (hβ : 0 ≤ β) (hG : Summable (G β))
    (hl : L ≤ r) (hr : r ≤ U) (hm : CountTV β L r U δ)
    {a d u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hM : 0 < M)
    (hat : weightSum β (box U) ≤ a) (hda : d ≤ a)
    (hd : weightSum β (radialBand U (2*U)) ≤ d)
    (h₁ : weightSum β (radialBand L r) ≤ 2*d)
    (h₂ : weightSum β (radialBand r U) ≤ 2*d) :
    let A := radialBand r U
    let E := weightSum β (bandStrip L r U)
    let s := u / a
    |transform β (box r) s - transform β (box U) s -
       transform β (box r) s * (1 - transform β A s)| ≤
      s*E + δ + 904 * u^2 * (d/a)^2 ∧
    |mean β (fun P => commonCount A P * expTest A s P) / a -
       (weightSum β A / a) * transform β (box r) s| ≤
      E/a + M*δ + 288/M + 904 * u * (d/a)^2 := by
  dsimp only
  obtain ⟨hb,hc⟩ := clock_costs hβ hG hl hr hat hda hd h₁ h₂
  have hD := pow_le_pow_left₀ (sub_nonneg.mpr (bubble_mono (G β)
    (show L ≤ 2*U by omega))) hc 2
  have hB := pow_le_pow_left₀ (show 0 ≤ bubble (G β) (2*U) from
    sum_nonneg fun z _ => sq_nonneg _) hb 2
  have hprod := mul_le_mul h₁ h₂ (weightSum_nonneg _ _) ((weightSum_nonneg _ _).trans h₁)
  have hs := div_nonneg hu ha.le
  have h1 := mul_le_mul_of_nonneg_left hD (sq_nonneg (u/a))
  have h2 := mul_le_mul_of_nonneg_left hprod (sq_nonneg (u/a))
  constructor
  · refine le_trans (laplace_difference hβ hG hl hr hs hm) ?_
    rw [show 904 * u^2 * (d/a)^2 = 904 * (u/a)^2 * d^2 by ring]
    linarith only [h1,h2]
  · rw [div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos ha]
    refine le_trans (div_le_div_of_nonneg_right
      (laplace_marker hβ hG hl hr hs (mul_pos ha hM) hm) ha.le) ?_
    rw [div_le_iff₀ ha]
    have h3 := mul_le_mul_of_nonneg_left hD hs
    have h4 := mul_le_mul_of_nonneg_left hprod hs
    have h5 := mul_le_mul_of_nonneg_left hB (show (0:ℝ) ≤ 2/(a*M) by positivity)
    have he : (weightSum β (bandStrip L r U)/a + M*δ + 288/M + 904*u*(d/a)^2)*a =
        weightSum β (bandStrip L r U) + a*M*δ + 2/(a*M) * (36*(2*a)^2) + 904*(u/a)*d^2 := by
      field_simp
      ring
    rw [he]
    linarith only [h3,h4,h5]

end
end IsingLattice.PalmEstimate
