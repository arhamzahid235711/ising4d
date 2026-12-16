import Ising4D.formal.PalmReciprocal
import Ising4D.formal.EndpointMass

/-!
# Infinite observation radius of the Palm intersection

The sampled components are finite, but the possible observation
radii are unbounded. All finite box observables are taken under the
same Palm law. Spin bubble tails control the error in the visit clock.
-/

namespace IsingLattice.PalmEstimate

open IsingCurrent Finset Filter
open scoped Classical Topology
noncomputable section

variable {β a d s p : ℝ} {U V n : ℕ} {R : ℕ → ℕ}

def fullCount (P : PalmPair) : ℝ := (commonSites P).card

def fullClock (β : ℝ) : ℝ := ∑' p, visit β p ^ 2

def fullVisitBubble (β : ℝ) : ℝ := fullClock β / 4

def fullTransform (β s : ℝ) : ℝ := mean β (fun P => palmExp s (fullCount P))

def reciprocal (β : ℝ) : ℝ := mean β (fun P => 1/fullCount P)

theorem visit_sq_summable (hβ : 0 ≤ β) (hG : Summable (G β)) :
    Summable (fun p => visit β p ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((G_sq_summable hβ hG).mul_left 4)
  intro p
  have hv := visit_bounds hβ hG p
  exact (pow_le_pow_left₀ ((G_nonneg hβ p).trans hv.1) hv.2 2).trans (le_of_eq (by ring))

theorem clock_tendsto (hβ : 0 ≤ β) (hG : Summable (G β)) :
    Tendsto (fun U => weightSum β (box U)) atTop (𝓝 (fullClock β)) := by
  have h : Tendsto (fun A => weightSum β A) atTop (𝓝 (fullClock β)) :=
    (visit_sq_summable hβ hG).hasSum
  exact h.comp tendsto_box

theorem spin_tendsto (hβ : 0 ≤ β) (hG : Summable (G β)) :
    Tendsto (bubble (G β)) atTop (𝓝 (infiniteBubble β)) := by
  have h : Tendsto (fun A : Finset Site => ∑ p ∈ A, G β p ^ 2) atTop
      (𝓝 (infiniteBubble β)) := (G_sq_summable hβ hG).hasSum
  exact h.comp tendsto_box

theorem clock_lower (hβ : 0 ≤ β) (hG : Summable (G β)) (U : ℕ) :
    1 ≤ weightSum β (box U) := by
  have ht : (0:Site) ∈ box U := by simp [mem_box]
  simpa only [visit_zero hβ hG,one_pow] using
    (single_le_sum (s := box U) (f := fun p => visit β p ^ 2)
      (fun _ _ => sq_nonneg _) ht)

theorem clock_upper (hβ : 0 ≤ β) (hG : Summable (G β)) (U : ℕ) :
    weightSum β (box U) ≤ fullClock β :=
  (visit_sq_summable hβ hG).sum_le_tsum _ fun _ _ => sq_nonneg _

theorem fullClock_bounds (hβ : 0 ≤ β) (hG : Summable (G β)) :
    infiniteBubble β ≤ fullClock β ∧ fullClock β ≤ 4 * infiniteBubble β := by
  refine ⟨(G_sq_summable hβ hG).tsum_le_tsum
    (fun p => pow_le_pow_left₀ (G_nonneg hβ _) (visit_bounds hβ hG p).1 2)
    (visit_sq_summable hβ hG), ?_⟩
  rw [infiniteBubble,← tsum_mul_left]
  refine (visit_sq_summable hβ hG).tsum_le_tsum ?_ ((G_sq_summable hβ hG).mul_left _)
  intro p
  have hv := visit_bounds hβ hG p
  exact (pow_le_pow_left₀ ((G_nonneg hβ p).trans hv.1) hv.2 2).trans (le_of_eq (by ring))

theorem clock_tail (hβ : 0 ≤ β) (hG : Summable (G β)) (U : ℕ) :
    fullClock β - weightSum β (box U) ≤ 4 * (infiniteBubble β - bubble (G β) U) := by
  refine le_of_tendsto_of_tendsto ((clock_tendsto hβ hG).sub_const _)
    (((spin_tendsto hβ hG).sub_const _).const_mul _) ?_
  filter_upwards [eventually_ge_atTop U] with V hV
  simp only [weightSum_box]
  linarith only [(visitBubble_increments hβ hG hV).2]

theorem commonCount_eventual (P : PalmPair) :
    ∀ᶠ U in atTop, commonCount (box U) P = fullCount P := by
  filter_upwards [tendsto_box.eventually (eventually_ge_atTop (commonSites P))] with U h
  rw [commonCount_card,inter_eq_right.mpr h]
  rfl

theorem commonCount_full (P : PalmPair) (U : ℕ) : commonCount (box U) P ≤ fullCount P := by
  rw [commonCount_card]
  exact Nat.cast_le.mpr (card_le_card inter_subset_right)

theorem fullCount_ge_one (hβ : 0 ≤ β) (P : PalmPair) (hp : commonLaw β 0 P ≠ 0) :
    1 ≤ fullCount P :=
  (commonCount_ge_one hβ 0 P hp).trans (commonCount_full P 0)

theorem fullMean (hβ : 0 ≤ β) (hG : Summable (G β)) :
    HasSum (fun P => commonLaw β 0 P * fullCount P) (fullClock β) := by
  let f (p : Site × PalmPair) := commonLaw β 0 p.2 * commonCount {p.1} p.2
  have hn : 0 ≤ f := fun p => mul_nonneg (commonLaw_nonneg hβ _ _) (commonCount_nonneg _ _)
  have hf (x : Site) : HasSum (fun P => f (x,P)) (visit β x ^ 2) := by
    simpa only [sum_singleton] using common_mean hβ hG {x}
  have hs : Summable f := by
    refine (summable_prod_of_nonneg hn).mpr ⟨fun x => (hf x).summable,?_⟩
    simp_rw [(hf _).tsum_eq]
    exact visit_sq_summable hβ hG
  have ht : HasSum f (fullClock β) := by
    have he := hs.tsum_prod
    simp_rw [(hf _).tsum_eq] at he
    unfold fullClock
    rw [← he]
    exact hs.hasSum
  have ht' := (Equiv.prodComm PalmPair Site).hasSum_iff.mpr ht
  refine ht'.prod_fiberwise fun P => ?_
  change HasSum (fun x => commonLaw β 0 P * commonCount {x} P)
    (commonLaw β 0 P * fullCount P)
  apply HasSum.mul_left
  have he : (∑ x ∈ commonSites P, commonCount {x} P) = fullCount P := by
    trans ∑ _ ∈ commonSites P, (1:ℝ)
    · exact sum_congr rfl fun x hx => by simp only [commonCount,sum_singleton,if_pos hx]
    · simp [fullCount]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun x hx => by simp [commonCount,hx]

theorem reciprocal_tendsto (hβ : 0 ≤ β) (hG : Summable (G β)) :
    Tendsto (fun V => mean β (fun P => 1/commonCount (box V) P)) atTop
      (𝓝 (reciprocal β)) := by
  let f (V : ℕ) (P : PalmPair) := commonLaw β 0 P * (1/commonCount (box V) P)
  let g (P : PalmPair) := commonLaw β 0 P * (1/fullCount P)
  have he (P) : Tendsto (fun V => f V P) atTop (𝓝 (g P)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [commonCount_eventual P] with V h
    simp [f,g,h]
  refine tendsto_tsum_of_dominated_convergence (commonLaw_mass hβ hG 0).summable he
    (Eventually.of_forall fun V P => ?_)
  rw [Real.norm_eq_abs]
  by_cases h : commonLaw β 0 P = 0
  · simp [f,h]
  have hx := commonCount_ge_one hβ V P h
  have hu := (zero_le_one.trans hx)
  change |commonLaw β 0 P * (1/commonCount (box V) P)| ≤ commonLaw β 0 P
  rw [abs_of_nonneg (mul_nonneg (commonLaw_nonneg hβ _ _) (div_nonneg zero_le_one hu))]
  exact mul_le_of_le_one_right (commonLaw_nonneg hβ _ _) (div_le_self zero_le_one hx)

theorem full_transform_tail (hβ : 0 ≤ β) (hG : Summable (G β)) (hs : 0 ≤ s) (U : ℕ) :
    |fullTransform β s - transform β (box U) s| ≤
      s*(fullClock β - weightSum β (box U)) := by
  have ht := (fullMean hβ hG).sub (common_mean hβ hG (box U))
  simp only [← mul_sub] at ht
  have hi : Integrable β (fun P => fullCount P - commonCount (box U) P) := ht.summable
  have he : mean β (fun P => fullCount P - commonCount (box U) P) =
      fullClock β - weightSum β (box U) := ht.tsum_eq
  rw [← he,← mean_const_mul]
  refine mean_abs_error hβ (integrable_unit hβ hG _
    (fun P => palmExp_bounds hs (Nat.cast_nonneg (commonSites P).card)))
    (integrable_unit hβ hG _ (expTest_bounds hs _)) (hi.const_mul s) fun P => ?_
  exact palmExp_diff hs (commonCount_nonneg _ _) (commonCount_full _ _)

theorem full_transform_lipschitz (hβ : 0 ≤ β) (hG : Summable (G β))
    {u : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) :
    |fullTransform β u - fullTransform β s| ≤ (u-s)*fullClock β := by
  have he : mean β fullCount = fullClock β := (fullMean hβ hG).tsum_eq
  have hi : Integrable β fullCount := (fullMean hβ hG).summable
  have hb (v : ℝ) (hv : 0 ≤ v) :
      Integrable β (fun P => palmExp v (fullCount P)) :=
    integrable_unit hβ hG _ fun P => palmExp_bounds hv (Nat.cast_nonneg _)
  rw [← he,← mean_const_mul]
  refine mean_abs_error hβ (hb _ (hs.trans hu)) (hb _ hs) (hi.const_mul _) fun P => ?_
  have ht := palmExp_diff (x := u) (y := s)
    (show 0 ≤ fullCount P from Nat.cast_nonneg _) hs hu
  simpa only [palmExp,mul_comm (fullCount P)] using ht

/-- Both the change of cutoff and the change of denominator are
paid by the omitted mean, using the same underlying clusters. -/
theorem full_transform_change (hβ : 0 ≤ β) (hG : Summable (G β))
    (hs : 0 ≤ s) (ha : 0 < a) (ht : weightSum β (box U) = a) :
    |fullTransform β (s/fullClock β) - scaled β a U s| ≤
      2*s*((fullClock β - a)/a) := by
  have hh := ht.ge.trans (clock_upper hβ hG U)
  have hp := ha.trans_le hh
  have h₁ := full_transform_lipschitz hβ hG (div_nonneg hs hp.le)
    (div_le_div_of_nonneg_left hs ha hh)
  rw [abs_sub_comm] at h₁
  have h₂ := full_transform_tail hβ hG (div_nonneg hs ha.le) U
  rw [ht] at h₂
  refine le_trans ((abs_sub_le _ (fullTransform β (s/a)) _).trans (add_le_add h₁ h₂))
    (le_of_eq ?_)
  field_simp
  ring

theorem full_mesh_transform (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hd : 0 < d) (hda : d ≤ a) (hs : 0 ≤ s) (hn : (n:ℝ)*d ≤ a)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) = a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n) :
    |fullTransform β (s/fullClock β) - 1/(1+s/2)^2| ≤
      8*s*((infiniteBubble β - bubble (G β) (R (n+1)))/a) +
        10535*(d/a)*(1+s)^2 := by
  have h₁ := full_transform_change hβ hG hs ha ht
  have h₂ := mesh_endpoint hβ hG ha hd hda hs hn hR ht hstart h
  refine le_trans ((abs_sub_le _ (scaled β a (R (n+1)) s) _).trans (add_le_add h₁ h₂))
    (add_le_add ?_ le_rfl)
  have hc := clock_tail hβ hG (R (n+1))
  rw [ht] at hc
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc ha.le)
    (show 0 ≤ 2*s by positivity)).trans (le_of_eq ?_)
  ring

theorem primitive_change (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hs : 0 ≤ s) (hu : U ≤ V) (ht : weightSum β (box U) = a) :
    |accum β a V s - accum β a U s| ≤ s^2*((fullClock β - a)/a) := by
  have hd (u : ℝ) :
      HasDerivAt (fun v => accum β a V v - accum β a U v)
        (scaled β a V u - scaled β a U u) u :=
    (primitive_deriv hβ hG ha (box V) u).sub (primitive_deriv hβ hG ha (box U) u)
  have h₁ (u : ℝ) (h : 0 ≤ u) (hus : u ≤ s) :
      |scaled β a V u - scaled β a U u| ≤ s*((fullClock β-a)/a) := by
    have he := transform_increment hβ hG (div_nonneg h ha.le) (box_mono hu)
    have hf := clock_jump β a hu
    rw [clock,clock,ht,← sub_div] at hf
    rw [div_mul_eq_mul_div,mul_div_assoc,← show (weightSum β (box V)-a)/a =
      weightSum β (box V \ box U)/a from hf] at he
    exact he.trans (mul_le_mul hus
      (div_le_div_of_nonneg_right (sub_le_sub (clock_upper hβ hG V) le_rfl) ha.le)
      (div_nonneg (sub_nonneg.mpr (ht.ge.trans (weightSum_mono β (box_mono hu)))) ha.le) hs)
  refine le_trans (integrate_error (F := fun v => accum β a V v - accum β a U v)
    hs (by simp [accum,primitive_zero]) hd h₁) (le_of_eq ?_)
  ring

theorem moment_mono (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hp : 0 ≤ p) (hu : U ≤ V) :
    mean β (fun P => (a/commonCount (box V) P)^p) ≤
      mean β (fun P => (a/commonCount (box U) P)^p) := by
  have hi (W : ℕ) : Integrable β (fun P => (a/commonCount (box W) P)^p) :=
    reciprocal_summable (observations hβ hG) (commonCount (box W))
      (commonCount_ge_one hβ W) ha hp
  refine hasSum_le (fun P => ?_) (hi V).hasSum (hi U).hasSum
  by_cases h : commonLaw β 0 P = 0
  · simp [h]
  have hU := zero_lt_one.trans_le (commonCount_ge_one hβ U P h)
  have hV := zero_lt_one.trans_le (commonCount_ge_one hβ V P h)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg ha.le hV.le)
    (div_le_div_of_nonneg_left ha.le hU (commonCount_mono (box_mono hu) P)) hp)
    (commonLaw_nonneg hβ _ _)

end
end IsingLattice.PalmEstimate
