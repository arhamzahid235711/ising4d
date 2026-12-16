import Ising4D.formal.LossWeight

/-!
# Two radii for the sum of the displaced losses

Before the spatial estimate, a constant loss in a convolution can
be much larger than the desired fraction of the bubble. If one
pole lies beyond R, split the other pole only at l ≤ R. This replaces
the constant by a multiple of (l/R)² and starts the square sum at l.
The displacement of the second mark is kept fixed during the split.
-/

namespace IsingLattice.Charges
noncomputable section
open Finset
open scoped Classical

variable {β I : ℝ} {l R : ℕ} {c d : Site}

theorem pole_thin (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (hR : 0 < R)
    (K : Finset Site) (hk : ∀ z ∈ K, z-c ∉ box R ∧ z-d ∈ box l) :
    (∑ z ∈ K, poleWeight β c d z) ≤ nearBudget I l R := by
  have hI := zero_le_one.trans (hir.one_le hβ)
  have hs : K.map (Equiv.subRight d).toEmbedding ⊆ box l := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
    exact (hk z hz).2
  have hb := (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => G_nonneg hβ _)).trans (infrared_box hβ hir l)
  rw [sum_map] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (div_nonneg hI (sq_nonneg (R:ℝ))))
  rw [mul_sum]
  refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_right ?_ (G_nonneg hβ _)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hir.outside hβ (hk z hz).1

theorem one_thin (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hR : 0 < R) (hl : l ≤ R) (d : Site) (K : Finset Site) (hk : ∀ z ∈ K, z-c ∉ box R) :
    (∑ z ∈ K, poleWeight β c d z) ≤
      infiniteBubble β - bubble (G β) l + nearBudget I l R := by
  let T := K.filter fun z => z-d ∈ box l
  have ht : T ⊆ K := filter_subset _ _
  rw [← sum_sdiff ht]
  refine add_le_add (sum_pole hβ hs _ ?_) (pole_thin hβ hir hR _ ?_)
  · exact fun z hz => ⟨fun h => hk z (mem_sdiff.mp hz).1 (box_mono hl h),
      fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)⟩
  · exact fun z hz => ⟨hk z (ht hz),(mem_filter.mp hz).2⟩

theorem both_thin (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hR : 0 < R) (hl : l ≤ R) (ha : 2*R < maxRadius (c-d)) (K : Finset Site) :
    (∑ z ∈ K, poleWeight β c d z) ≤
      infiniteBubble β - bubble (G β) l + nearBudget I l R + nearBudget I l R := by
  let T := K.filter fun z => z-c ∈ box l
  have ht : T ⊆ K := filter_subset _ _
  let U := (K \ T).filter fun z => z-d ∈ box l
  have hu : U ⊆ K \ T := filter_subset _ _
  rw [← sum_sdiff ht,← sum_sdiff hu]
  refine add_le_add (add_le_add (sum_pole hβ hs _ ?_) (pole_thin hβ hir hR _ ?_)) ?_
  · intro z hz
    have h := (mem_sdiff.mp hz).1
    exact ⟨fun ha => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,ha⟩),
      fun hb => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨h,hb⟩)⟩
  · intro z hz
    have hzd := (mem_filter.mp hz).2
    refine ⟨?_,hzd⟩
    intro hzc
    have h1 := maxRadius_le.mpr hzd
    have h2 := maxRadius_le.mpr hzc
    have h3 := maxRadius_triangle d z c
    rw [maxRadius_symm c z] at h3
    omega
  simp_rw [pole_comm β c d]
  refine pole_thin hβ hir hR T fun z hz => ⟨?_,(mem_filter.mp hz).2⟩
  intro h
  have h1 := maxRadius_le.mpr (mem_filter.mp hz).2
  have h2 := maxRadius_le.mpr h
  have h3 := maxRadius_triangle d z c
  rw [maxRadius_symm c z] at h3
  omega

theorem four_thin (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hR : 0 < R) (hl : l ≤ R) (ha : 2*R < maxRadius (c-d)) (K : Finset Site)
    (hk : ∀ z ∈ K, z-c ∉ box R ∧ z-d ∉ box R) (u : Site) :
    (∑ z ∈ K, (G β (z-c) + G β (z+u-c)) * (G β (z-d) + G β (z+u-d))) ≤
      4 * (infiniteBubble β - bubble (G β) l + nearBudget I l R) := by
  have h0 := sum_pole (c := c) (d := d) (R := l) hβ hs K (fun z hz =>
    ⟨fun h => (hk z hz).1 (box_mono hl h),fun h => (hk z hz).2 (box_mono hl h)⟩)
  have h1 := one_thin hβ hs hir hR hl (d-u) K (fun z hz => (hk z hz).1)
  have h2 := one_thin hβ hs hir hR hl (c-u) K (fun z hz => (hk z hz).2)
  have h3 := both_thin hβ hs hir hR hl (c := c-u) (d := d-u)
    (by rwa [sub_sub_sub_cancel_right]) K
  have he (z : Site) :
      (G β (z-c) + G β (z+u-c)) * (G β (z-d) + G β (z+u-d)) =
      poleWeight β c d z + poleWeight β c (d-u) z +
      poleWeight β d (c-u) z + poleWeight β (c-u) (d-u) z := by
    unfold poleWeight
    rw [show z-(c-u) = z+u-c by abel,show z-(d-u) = z+u-d by abel]
    ring
  simp_rw [he,sum_add_distrib]
  linarith only [h0,h1,h2,h3]

theorem sum_loss_thin (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hR : 0 < R) (hl : l ≤ R) (ha : 2*R < maxRadius (c-d)) (r : ℕ) (K : Finset Site)
    (hk : ∀ z ∈ K, z-c ∉ box R ∧ z-d ∉ box R) :
    (∑ z ∈ K, lossWeight β c d r z) ≤
      4 * (infiniteBubble β - bubble (G β) r) *
        (infiniteBubble β - bubble (G β) l + nearBudget I l R) := by
  let f := fun u => if u ∈ box r then (0:ℝ) else G β u^2
  let e := 4 * (infiniteBubble β - bubble (G β) l + nearBudget I l R)
  have h0 : Summable (fun u => if u ∈ box r then G β u^2 else (0:ℝ)) :=
    summable_of_ne_finset_zero (s := box r) (fun _ h => if_neg h)
  have he : f = fun u => G β u^2 - (if u ∈ box r then G β u^2 else (0:ℝ)) := by
    funext u
    unfold f
    split <;> simp
  have hf : HasSum f (infiniteBubble β - bubble (G β) r) := by
    rw [he]
    have hs' := h0.hasSum
    rw [tsum_eq_sum (s := box r) (fun _ h => if_neg h)] at hs'
    simp only [sum_ite_mem,inter_self] at hs'
    exact (G_sq_summable hβ hs).hasSum.sub hs'
  have hsumm (z) (_ : z ∈ K) := lossTerm_summable hβ hs c d r z
  change (∑ z ∈ K, ∑' u, lossTerm β c d r z u) ≤ _
  rw [← Summable.tsum_finsetSum hsumm]
  refine le_trans ((summable_sum hsumm).tsum_le_tsum ?_ (hf.summable.mul_right e))
    ((hf.mul_right e).tsum_eq.trans (by unfold e; ring)).le
  intro u
  by_cases hu : u ∈ box r
  · simp [f,hu,lossTerm]
  simpa only [f,e,lossTerm,if_neg hu,mul_assoc,mul_sum] using
    mul_le_mul_of_nonneg_left (four_thin hβ hs hir hR hl ha K hk u) (sq_nonneg (G β u))

end
end IsingLattice.Charges
