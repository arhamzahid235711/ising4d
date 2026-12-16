import Ising4D.formal.MarkPrice
import Ising4D.formal.PriceShift

/-!
# Finite marked price at z and the infinite-volume price w

Translate the entire finite spin graph by -z. Both the inherited
lexicographic order and the observable radius are then those at zero.
For each prescribed cluster the integrand tends to the free local
price. The resulting cluster sum uses a moving dominated limit.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter IsingCurrent Cylinder Depleted
open scoped Classical Topology FreeEndpoint

variable {β : ℝ} {S : Finset Site}

theorem spinShift_surjective (S : Finset Site) (v : Site) :
    Function.Surjective (spinShiftInclusion S v).vertices := by
  intro x
  obtain ⟨u,hu,hh⟩ := mem_map.mp x.property
  exact ⟨⟨u,hu⟩,Subtype.ext hh⟩

def centredHoles (v : Site) (r : ℕ) (K : Finset Site) : Set Site :=
  earlier 0 (shiftCluster (-v) K) ∩ ↑(box r)

def localMarkedCost (β : ℝ) (v : Site) (d r : ℕ) (S K : Finset Site) : ℝ :=
  finiteLocalCost β (centredHoles v r K) d (star β) (star β) (shiftCluster (-v) S)

theorem beforeMark_centred (z : S) (r : ℕ) (P : Set S) (u : S) :
    (spinShiftInclusion S (-z.val)).vertices u ∈
      pullback (S.map (shift (-z.val))) (centredHoles z.val r (liftCluster S P)) ↔
      u ∈ beforeMark S z r P := by
  have he := earlier_shift (liftCluster S P) z.val (-z.val)
  rw [add_neg_cancel] at he
  change (shift (-z.val) u.val ∈ earlier 0 (shiftCluster (-z.val) (liftCluster S P)) ∧
    u.val + -z.val ∈ box r) ↔ _ ∧ _
  rw [he,(shift (-z.val)).injective.mem_set_image,mem_earlier,mem_liftCluster,
    Ordered.prior,mem_filter,Set.mem_toFinset,← maxRadius_le]
  rfl

theorem localMark_eq (β : ℝ) (z : S) (d r : ℕ) (P : Set S)
    (hw : incidentEdges 0 ⊆ window (shiftCluster (-z.val) S)) :
    localMarkedCost β z.val d r S (liftCluster S P) = localMark β S z d r P := by
  let i := spinShiftInclusion S (-z.val)
  have hz : (i.vertices z).val = 0 := add_neg_cancel _
  unfold localMarkedCost
  rw [shiftCluster_apply,finiteLocalCost_eq β _ d _ _ (i.vertices z) hz hw]
  exact Price.localCost_equiv i (shiftEdges_surjective S _) (spinShift_surjective S _)
    (fun _ => rfl) d β z (fun _ => rfl) (fun _ => rfl) (beforeMark_centred z r P)

theorem localMarkedCost_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (v : Site)
    (d r : ℕ) (S K : Finset Site) : |localMarkedCost β v d r S K| ≤ 16*β := by
  have hb : ∀ u ∈ Set.uIoc 0 β,
      ‖density β (centredHoles v r K) d (star β) (star β) (shiftCluster (-v) S) u‖ ≤ 16 := by
    rw [Set.uIoc_of_le hβ]
    intro u hu
    refine (density_bound hβ hs (Set.Ioc_subset_Icc_self hu) _ _
      (star_bound hβ hs) (star_bound hβ hs) _).trans_eq ?_
    have hχ := (chi_pos hβ hs).ne'
    field_simp
    ring
  simpa only [localMarkedCost,finiteLocalCost,Real.norm_eq_abs,sub_zero,abs_of_nonneg hβ] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

def volumePrice (β : ℝ) (v : Site) (d r : ℕ) (S : Finset Site) : ℝ :=
  ∑' K, finitePalm S β v K * localMarkedCost β v d r S K

theorem volumePrice_eq (β : ℝ) (z : S) (d r : ℕ)
    (hw : incidentEdges 0 ⊆ window (shiftCluster (-z.val) S)) :
    volumePrice β z.val d r S = markPrice β S z d r := by
  rw [volumePrice,finitePalm_test S β z,markPrice]
  exact sum_congr rfl fun P _ => congrArg (_ * ·) (localMark_eq β z d r P hw)

theorem markPrice_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (v : Site) (d r : ℕ) :
    Tendsto (volumePrice β v d r) atTop (𝓝 (w β d r)) := by
  have ht (K : Finset Site) : Tendsto (fun S => localMarkedCost β v d r S K) atTop
      (𝓝 (localPrice (U β d) r (shiftCluster (-v) K))) :=
    (finiteLocalCost_tendsto hβ hs (centredHoles v r K) d (star_bound hβ hs)
      (star_bound hβ hs)).comp (shiftCluster_tendsto (-v))
  have hm := finitePalm_bounded hβ hs v (localMarkedCost_bound hβ hs v d r) ht
  have he : (∑' K, palmLaw β v K * localPrice (U β d) r (shiftCluster (-v) K)) = w β d r := by
    rw [← (shiftCluster v).tsum_eq,w,priceMean,Loss.mean]
    exact tsum_congr fun K => by
      rw [shiftCluster_cancel]
      have h := palmLaw_shift hβ 0 v K
      rw [zero_add] at h
      rw [h]
  rw [he] at hm
  exact hm

/-- The cutoff set may depend on the fixed temperature. Take the
finite-volume limit after fixing this set. -/
theorem markPrice_eventually (hβ : 0 ≤ β) (hs : Summable (G β)) (d r : ℕ) (A : Finset Site)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ S : Finset Site in atTop, ∀ z : S, z.val ∈ A →
      |markPrice β S z d r - w β d r| ≤ ε := by
  have ht (v : Site) : ∀ᶠ S : Finset Site in atTop, ∀ z : S, z.val = v →
      |markPrice β S z d r - w β d r| ≤ ε := by
    filter_upwards [(markPrice_tendsto hβ hs v d r).eventually (Metric.ball_mem_nhds _ he),
      (shiftCluster_tendsto (-v)).eventually (eventually_window (incidentEdges 0))] with S hs' hw z hz
    subst v
    rw [← volumePrice_eq β z d r hw]
    exact (Real.dist_eq _ _ ▸ (Metric.mem_ball.mp hs')).le
  have hu : ∀ᶠ S : Finset Site in atTop, ∀ v ∈ A, ∀ z : S, z.val = v →
      |markPrice β S z d r - w β d r| ≤ ε := (eventually_all_finset A).mpr (fun v _ => ht v)
  filter_upwards [hu] with S hS z hz
  exact hS z.val hz z rfl

end
end IsingLattice.Charges
