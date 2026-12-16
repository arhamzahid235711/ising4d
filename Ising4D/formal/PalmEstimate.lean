import Ising4D.formal.PalmStrip

/-!
# The averaged error of marking a common visit

Expectation is always against the two independent rooted components in
the infinite free lattice. No mixing estimate enters in this file.
-/

namespace IsingLattice.PalmEstimate

open Finset IsingCurrent.Palm
open scoped Classical
noncomputable section

variable {β s : ℝ} {L r U : ℕ}

def mean (β : ℝ) (f : PalmPair → ℝ) : ℝ := ∑' P, commonLaw β 0 P * f P

def Integrable (β : ℝ) (f : PalmPair → ℝ) : Prop :=
  Summable fun P => commonLaw β 0 P * f P

def weightSum (β : ℝ) (A : Finset Site) : ℝ := ∑ p ∈ A, visit β p ^ 2

def expTest (A : Finset Site) (s : ℝ) (P : PalmPair) : ℝ := palmExp s (commonCount A P)

def transform (β : ℝ) (A : Finset Site) (s : ℝ) : ℝ := mean β (expTest A s)

theorem weightSum_nonneg (β : ℝ) (A : Finset Site) : 0 ≤ weightSum β A :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem weightSum_box (β : ℝ) (R : ℕ) : weightSum β (box R) = 4 * visitBubble β R := by
  rw [visitBubble,mul_div_cancel₀ _ (show (4 : ℝ) ≠ 0 by norm_num)]
  rfl

theorem weightSum_band {r U : ℕ} (hr : r ≤ U) (β : ℝ) :
    weightSum β (radialBand r U) = 4 * (visitBubble β U - visitBubble β r) := by
  rw [mul_sub,← weightSum_box,← weightSum_box]
  exact eq_sub_iff_add_eq.mpr (sum_sdiff (box_mono hr))

theorem expTest_bounds (hs : 0 ≤ s) (A : Finset Site) (P : PalmPair) :
    0 ≤ expTest A s P ∧ expTest A s P ≤ 1 :=
  palmExp_bounds hs (commonCount_nonneg _ _)

theorem mean_commonCount (hβ : 0 ≤ β) (hG : Summable (G β)) (A : Finset Site) :
    mean β (commonCount A) = weightSum β A :=
  (common_mean hβ hG A).tsum_eq

theorem Integrable.hasSum {f : PalmPair → ℝ} (h : Integrable β f) :
    HasSum (fun P => commonLaw β 0 P * f P) (mean β f) :=
  Summable.hasSum h

theorem integrable_bounded (hβ : 0 ≤ β) (hG : Summable (G β))
    (f : PalmPair → ℝ) {M : ℝ} (hf : ∀ P, |f P| ≤ M) :
    Integrable β f :=
  common_test_summable hβ hG 0 f hf

theorem integrable_unit (hβ : 0 ≤ β) (hG : Summable (G β))
    (f : PalmPair → ℝ) (hf : ∀ P, 0 ≤ f P ∧ f P ≤ 1) :
    Integrable β f :=
  integrable_bounded hβ hG f fun P => (abs_of_nonneg (hf P).1).trans_le (hf P).2

theorem integrable_count (hβ : 0 ≤ β) (hG : Summable (G β)) (A : Finset Site)
    (f : PalmPair → ℝ) (hf : ∀ P, 0 ≤ f P ∧ f P ≤ commonCount A P) :
    Integrable β f :=
  Summable.of_nonneg_of_le (fun P => mul_nonneg (commonLaw_nonneg hβ 0 P) (hf P).1)
    (fun P => mul_le_mul_of_nonneg_left (hf P).2 (commonLaw_nonneg hβ 0 P))
    (common_mean hβ hG A).summable

theorem Integrable.const_mul {f : PalmPair → ℝ} (hf : Integrable β f) (c : ℝ) :
    Integrable β (fun P => c * f P) := by
  have ht := (hf.hasSum.mul_left c).summable
  simpa only [mul_left_comm c] using ht

theorem mean_const_mul (β : ℝ) (f : PalmPair → ℝ) (c : ℝ) :
    mean β (fun P => c * f P) = c * mean β f := by
  rw [mean,mean,← tsum_mul_left]
  exact tsum_congr fun P => mul_left_comm _ _ _

theorem mean_sub {f g : PalmPair → ℝ} (hf : Integrable β f) (hg : Integrable β g) :
    mean β (fun P => f P - g P) = mean β f - mean β g := by
  simp_rw [mean,mul_sub]
  exact Summable.tsum_sub hf hg

theorem mean_abs_error (hβ : 0 ≤ β) {f g h : PalmPair → ℝ}
    (hf : Integrable β f) (hg : Integrable β g) (hh : Integrable β h)
    (he : ∀ P, |f P - g P| ≤ h P) :
    |mean β f - mean β g| ≤ mean β h := by
  have hl := hf.hasSum.sub hg.hasSum
  apply abs_le.mpr
  constructor
  · refine hasSum_le (fun P => ?_) hh.hasSum.neg hl
    rw [← mul_sub,← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (he P)).1 (commonLaw_nonneg hβ 0 P)
  · refine hasSum_le (fun P => ?_) hl hh.hasSum
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (he P)).2 (commonLaw_nonneg hβ 0 P)

theorem transform_bounds (hβ : 0 ≤ β) (hG : Summable (G β)) (hs : 0 ≤ s)
    (A : Finset Site) : 0 ≤ transform β A s ∧ transform β A s ≤ 1 := by
  refine ⟨tsum_nonneg fun P => mul_nonneg (commonLaw_nonneg hβ 0 P) (expTest_bounds hs A P).1,?_⟩
  exact hasSum_le (fun P => mul_le_of_le_one_right (commonLaw_nonneg hβ 0 P)
    (expTest_bounds hs A P).2) (integrable_unit hβ hG _ (expTest_bounds hs A)).hasSum
    (commonLaw_mass hβ hG 0)

theorem transform_increment (hβ : 0 ≤ β) (hG : Summable (G β)) (hs : 0 ≤ s)
    {A B : Finset Site} (h : A ⊆ B) :
    |transform β B s - transform β A s| ≤ s * weightSum β (B \ A) := by
  rw [← mean_commonCount hβ hG,← mean_const_mul]
  refine mean_abs_error hβ (integrable_unit hβ hG _ (expTest_bounds hs B))
    (integrable_unit hβ hG _ (expTest_bounds hs A))
    (Integrable.const_mul ((common_mean hβ hG (B \ A)).summable) s) ?_
  intro P
  rw [commonCount_sdiff h P]
  exact palmExp_diff hs (commonCount_nonneg A P) (commonCount_mono h P)

theorem one_sub_transform (hβ : 0 ≤ β) (hG : Summable (G β)) (hs : 0 ≤ s)
    (A : Finset Site) : 1 - transform β A s ≤ s * weightSum β A := by
  have ht := (commonLaw_mass hβ hG 0).sub
    (integrable_unit hβ hG _ (expTest_bounds hs A)).hasSum
  refine hasSum_le (fun P => ?_) ht ((common_mean hβ hG A).mul_left s)
  rw [mul_left_comm s]
  have h := mul_le_mul_of_nonneg_left
    (one_sub_palmExp (s := s) (x := commonCount A P)) (commonLaw_nonneg hβ 0 P)
  simpa only [mul_sub,mul_one] using h

theorem integrable_exp_count (hβ : 0 ≤ β) (hG : Summable (G β)) (hs : 0 ≤ s)
    (A B : Finset Site) :
    Integrable β (fun P => commonCount A P * expTest B s P) :=
  integrable_count hβ hG A _ fun P =>
    ⟨mul_nonneg (commonCount_nonneg _ _) (expTest_bounds hs B P).1,
      mul_le_of_le_one_right (commonCount_nonneg _ _) (expTest_bounds hs B P).2⟩

theorem integrable_exp_difference (hβ : 0 ≤ β) (hG : Summable (G β)) (hs : 0 ≤ s)
    (A B : Finset Site) :
    Integrable β (fun P => expTest B s P * (1 - expTest A s P)) :=
  integrable_unit hβ hG _ fun P =>
    ⟨mul_nonneg (expTest_bounds hs B P).1 (sub_nonneg.mpr (expTest_bounds hs A P).2),
      mul_le_one₀ (expTest_bounds hs B P).2 (sub_nonneg.mpr (expTest_bounds hs A P).2)
        (sub_le_self _ (expTest_bounds hs A P).1)⟩

theorem mean_strip_error (hβ : 0 ≤ β) (hG : Summable (G β)) (hu : L ≤ U)
    {f g : PalmPair → ℝ} (hf : Integrable β f) (hg : Integrable β g)
    {c d : ℝ} (hd : 0 ≤ d) (he : ∀ P, |f P - g P| ≤
      c * commonCount (bandStrip L r U) P + d * commonPairs (farPairs U L) P) :
    |mean β f - mean β g| ≤ c * weightSum β (bandStrip L r U) +
      d * (36 * (bubble (G β) (2*U) - bubble (G β) L) ^ 2) := by
  let H := fun P => c * commonCount (bandStrip L r U) P + d * commonPairs (farPairs U L) P
  have hH : HasSum (fun P => commonLaw β 0 P * H P)
      (c * weightSum β (bandStrip L r U) + d * mean β (commonPairs (farPairs U L))) := by
    have ht := common_pairs_sum hβ hG (farPairs U L)
    have hp : HasSum (fun P => commonLaw β 0 P * commonPairs (farPairs U L) P)
        (mean β (commonPairs (farPairs U L))) := ht.summable.hasSum
    refine (((common_mean hβ hG _).mul_left c).add (hp.mul_left d)).congr_fun fun P => ?_
    unfold H
    ring
  refine le_trans (mean_abs_error hβ hf hg hH.summable he) ?_
  rw [mean,hH.tsum_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (common_far_moment hβ hG U L hu) hd)

theorem centeredSum_integrable (hβ : 0 ≤ β) (hG : Summable (G β)) (hs : 0 ≤ s)
    (L r U : ℕ) : Integrable β (centeredSum L r U s) := by
  refine integrable_count hβ hG (radialBand r U) _ fun P => ?_
  constructor
  · refine sum_nonneg fun p _ => ?_
    split
    · exact (palmExp_bounds hs (commonCount_nonneg _ _)).1
    · exact le_rfl
  · refine sum_le_sum fun p _ => ?_
    split
    · exact (palmExp_bounds hs (commonCount_nonneg _ _)).2
    · exact le_rfl

/-- The first two lines of eq:laplacemarker, before division by the
clock. The equality of the recentered and original marked sums is exact. -/
theorem averaged_marker (hβ : 0 ≤ β) (hG : Summable (G β))
    (hl : L ≤ r) (hr : r ≤ U) (hs : 0 ≤ s) :
    |mean β (fun P => commonCount (radialBand r U) P * expTest (radialBand r U) s P)
     - mean β (fun P => commonCount (radialBand r U) P * expTest (box L) s P)| ≤
      weightSum β (bandStrip L r U) +
        s * (36 * (bubble (G β) (2*U) - bubble (G β) L) ^ 2) := by
  have ht : mean β (centeredSum L r U s) =
      mean β (fun P => commonCount (radialBand r U) P * expTest (box L) s P) :=
    common_annulus_transport hβ hG (radialBand r U) (radialBand_neg r U)
      (expTest (box L) s) (M := 1) (fun P => (abs_of_nonneg (expTest_bounds hs _ _).1).trans_le
        (expTest_bounds hs _ _).2)
  rw [← ht]
  simpa only [one_mul] using mean_strip_error (r := r) hβ hG (hl.trans hr)
    (integrable_exp_count hβ hG hs (radialBand r U) (radialBand r U))
    (centeredSum_integrable hβ hG hs L r U) (c := 1) hs
    (fun P => by rw [one_mul]; exact marked_strip_bound hl hs P)

theorem transform_sub (hβ : 0 ≤ β) (hG : Summable (G β)) (hr : r ≤ U)
    (hs : 0 ≤ s) :
    transform β (box r) s - transform β (box U) s =
      mean β (fun P => expTest (box r) s P * (1 - expTest (radialBand r U) s P)) := by
  unfold transform
  rw [← mean_sub (integrable_unit hβ hG _ (expTest_bounds hs (box r)))
    (integrable_unit hβ hG _ (expTest_bounds hs (box U)))]
  congr 1
  funext P
  rw [mul_sub,mul_one]
  congr 1
  unfold expTest palmExp radialBand
  rw [commonCount_sdiff (box_mono hr),← Real.exp_add]
  congr 1
  ring

/-- Drop the preceding band only in the bounded inner factor.
The new band is kept in the expectation, so no independence or
conditioning has yet been used. -/
theorem averaged_adjacent (hβ : 0 ≤ β) (hG : Summable (G β))
    (hl : L ≤ r) (hr : r ≤ U) (hs : 0 ≤ s) :
    |transform β (box r) s - transform β (box U) s -
      mean β (fun P => expTest (box L) s P * (1 - expTest (radialBand r U) s P))| ≤
      s * weightSum β (bandStrip L r U) +
        s^2 * (36 * (bubble (G β) (2*U) - bubble (G β) L) ^ 2) := by
  rw [transform_sub hβ hG hr hs]
  exact mean_strip_error hβ hG (hl.trans hr)
    (integrable_exp_difference hβ hG hs _ _) (integrable_exp_difference hβ hG hs _ _)
    (sq_nonneg s) (adjacent_strip_bound hl hr hs)

theorem weightSum_mono (β : ℝ) {A B : Finset Site} (h : A ⊆ B) :
    weightSum β A ≤ weightSum β B :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem strip_weight_le (β : ℝ) (r : ℕ) (hu : L ≤ U) :
    weightSum β (bandStrip L r U) ≤
      weightSum β (radialBand r (r+L)) + weightSum β (radialBand (U-L) U) := by
  refine le_trans (weightSum_mono β (bandStrip_cover hu)) ?_
  unfold weightSum
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem box_card (r : ℕ) : (box r).card = (2*r+1)^4 := by
  rw [box,Fintype.card_piFinset_const,Int.card_Icc]
  congr 1
  omega

theorem band_card (hr : 0 < r) (hl : L ≤ r) :
    ((radialBand r (r+L)).card : ℝ) ≤ 1000 * L * (r:ℝ)^3 := by
  have hsub := box_mono (show r ≤ r+L by omega)
  rw [radialBand,card_sdiff hsub,Nat.cast_sub (card_le_card hsub),
    box_card,box_card]
  push_cast
  let x := 2*((r:ℝ)+L)+1
  let y := 2*(r:ℝ)+1
  let a := 5*(r:ℝ)
  have hy : 0 ≤ y := by unfold y; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hxy : y ≤ x := by unfold x y; linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hxa : x ≤ a := by
    unfold x a
    have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
    have h₂ : (L:ℝ) ≤ r := by exact_mod_cast hl
    linarith only [h₁,h₂]
  have ha := hx.trans hxa
  have hya := hxy.trans hxa
  have h₁ : x+y ≤ 2*a := by linarith only [hxa,hya]
  have h₂ : x^2+y^2 ≤ 2*a^2 := by
    linarith only [pow_le_pow_left₀ hx hxa 2,pow_le_pow_left₀ hy hya 2]
  change x^4-y^4 ≤ _
  calc
    _ = 2*(L:ℝ) * ((x+y)*(x^2+y^2)) := by unfold x y; ring
    _ ≤ 2*(L:ℝ) * ((2*a)*(2*a^2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold a; ring

/-- The pointwise spin estimate is used only on the shell itself. -/
theorem band_weight (hβ : 0 ≤ β) (hG : Summable (G β)) (hr : 0 < r) (hl : L ≤ r)
    (C : ℝ) (hC : ∀ p ∈ radialBand r (r+L), G β p ≤ C / (r:ℝ)^2) :
    weightSum β (radialBand r (r+L)) ≤ 4000 * C^2 * L / r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  calc
    _ ≤ ∑ _p ∈ radialBand r (r+L), (2 * (C / (r:ℝ)^2))^2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl',hu'⟩ := IsingLattice.visit_bounds hβ hG p
      exact pow_le_pow_left₀ ((G_nonneg hβ p).trans hl')
        (hu'.trans (mul_le_mul_of_nonneg_left (hC p hp) (by norm_num))) 2
    _ = ((radialBand r (r+L)).card : ℝ) * (2*(C/(r:ℝ)^2))^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 1000 * L * (r:ℝ)^3 * (2*(C/(r:ℝ)^2))^2 :=
      mul_le_mul_of_nonneg_right (band_card hr hl) (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem strip_weight (hβ : 0 ≤ β) (hG : Summable (G β)) (hr : 0 < r)
    (hl : L ≤ r) (hu : r+L ≤ U)
    (C : ℝ) (hC : ∀ n : ℕ, 0 < n → ∀ p ∉ box n, G β p ≤ C / (n:ℝ)^2) :
    weightSum β (bandStrip L r U) ≤ 8000 * C^2 * L / r := by
  have hrs : r ≤ U-L := by omega
  have hb {n : ℕ} (hn : r ≤ n) :
      weightSum β (radialBand n (n+L)) ≤ 4000 * C^2 * L / n :=
    band_weight hβ hG (hr.trans_le hn) (hl.trans hn) C
      (fun p hp => hC n (hr.trans_le hn) p (mem_sdiff.mp hp).2)
  have ho := hb hrs
  rw [Nat.sub_add_cancel (show L ≤ U by omega)] at ho
  have hd : 4000 * C^2 * L / (U-L : ℕ) ≤ 4000 * C^2 * L / r :=
    div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hr) (by exact_mod_cast hrs)
  refine le_trans (strip_weight_le β r (by omega)) ?_
  refine le_trans (add_le_add (hb le_rfl) (ho.trans hd)) (le_of_eq ?_)
  ring

end
end IsingLattice.PalmEstimate
