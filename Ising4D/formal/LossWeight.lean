import Ising4D.formal.PoleWeight

/-!
# The sum of the four relative price losses

Hold the displacement u of the second mark fixed. The two factors
can each use the original mark or the displaced one. If both use
the displaced mark, the two near boxes are disjoint. A mixed choice
needs only the unshifted pole to be far. All estimates remain uniform
in u. The final sum over u costs the actual spin bubble tail.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset
open scoped Classical

variable {β I : ℝ} {c d z : Site} {r R : ℕ}

theorem sum_pole_near (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (hR : 0 < R)
    (K : Finset Site) (hk : ∀ z ∈ K, z-c ∉ box R ∧ z-d ∈ box R) :
    (∑ z ∈ K, poleWeight β c d z) ≤ nearBudget I R R := by
  have hI := zero_le_one.trans (hir.one_le hβ)
  have hs : K.map (Equiv.subRight d).toEmbedding ⊆ box R := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
    exact (hk z hz).2
  have hb := (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => G_nonneg hβ _)).trans (infrared_box hβ hir R)
  rw [sum_map] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (div_nonneg hI (sq_nonneg (R:ℝ))))
  rw [mul_sum]
  refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_right ?_ (G_nonneg hβ _)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hir.outside hβ (hk z hz).1

theorem sum_one_far (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hR : 0 < R) (d : Site) (K : Finset Site) (hk : ∀ z ∈ K, z-c ∉ box R) :
    (∑ z ∈ K, poleWeight β c d z) ≤
      infiniteBubble β - bubble (G β) R + nearBudget I R R := by
  let T := K.filter fun z => z-d ∈ box R
  have ht : T ⊆ K := filter_subset _ _
  rw [← sum_sdiff ht]
  refine add_le_add (sum_pole hβ hs _ ?_) (sum_pole_near hβ hir hR _ ?_)
  · exact fun z hz => ⟨hk z (mem_sdiff.mp hz).1,
      fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)⟩
  · exact fun z hz => ⟨hk z (ht hz),(mem_filter.mp hz).2⟩

theorem sum_separated (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hR : 0 < R) (ha : 2*R < maxRadius (c-d)) (K : Finset Site) :
    (∑ z ∈ K, poleWeight β c d z) ≤
      infiniteBubble β - bubble (G β) R + nearBudget I R R + nearBudget I R R := by
  let T := K.filter fun z => z-c ∈ box R
  have ht : T ⊆ K := filter_subset _ _
  rw [← sum_sdiff ht]
  refine add_le_add (sum_one_far hβ hs hir hR _ _ ?_) ?_
  · exact fun z hz h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
  simp_rw [pole_comm β c d]
  refine sum_pole_near hβ hir hR T fun z hz => ⟨?_,(mem_filter.mp hz).2⟩
  intro h
  have h1 := maxRadius_le.mpr (mem_filter.mp hz).2
  have h2 := maxRadius_le.mpr h
  have h3 := maxRadius_triangle d z c
  rw [maxRadius_symm c z] at h3
  omega

theorem four_poles (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hR : 0 < R) (ha : 2*R < maxRadius (c-d)) (K : Finset Site)
    (hk : ∀ z ∈ K, z-c ∉ box R ∧ z-d ∉ box R) (u : Site) :
    (∑ z ∈ K, (G β (z-c) + G β (z+u-c)) * (G β (z-d) + G β (z+u-d))) ≤
      4 * (infiniteBubble β - bubble (G β) R + nearBudget I R R) := by
  have h0 := sum_pole hβ hs K hk
  have h1 := sum_one_far hβ hs hir hR (d-u) K (fun z hz => (hk z hz).1)
  have h2 := sum_one_far hβ hs hir hR (c-u) K (fun z hz => (hk z hz).2)
  have h3 := sum_separated hβ hs hir hR (c := c-u) (d := d-u)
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

def lossTerm (β : ℝ) (c d : Site) (r : ℕ) (z u : Site) : ℝ :=
  if u ∈ box r then 0 else
    G β u ^ 2 * (G β (z-c) + G β (z+u-c)) * (G β (z-d) + G β (z+u-d))

theorem lossTerm_bounds (hβ : 0 ≤ β) (c d : Site) (r : ℕ) (z u : Site) :
    0 ≤ lossTerm β c d r z u ∧ lossTerm β c d r z u ≤ G β u^2 * 4 := by
  unfold lossTerm
  split
  · exact ⟨le_rfl,by positivity⟩
  have hg (x y : Site) : 0 ≤ G β x + G β y := add_nonneg (G_nonneg hβ _) (G_nonneg hβ _)
  have hl (x y : Site) : G β x + G β y ≤ 2 := by
    linarith only [G_le_one hβ x,G_le_one hβ y]
  rw [mul_assoc]
  refine ⟨mul_nonneg (sq_nonneg _) (mul_nonneg (hg _ _) (hg _ _)),?_⟩
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul (hl _ _) (hl _ _) (hg _ _) (by norm_num)).trans (by norm_num))
      (sq_nonneg _)

theorem lossTerm_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (c d : Site) (r : ℕ) (z : Site) :
    Summable (lossTerm β c d r z) :=
  Summable.of_nonneg_of_le (fun u => (lossTerm_bounds hβ c d r z u).1)
    (fun u => (lossTerm_bounds hβ c d r z u).2) ((G_sq_summable hβ hs).mul_right 4)

theorem lossWeight_nonneg (hβ : 0 ≤ β) (c d : Site) (r : ℕ) (z : Site) :
    0 ≤ lossWeight β c d r z :=
  tsum_nonneg fun u => (lossTerm_bounds hβ c d r z u).1

theorem sum_loss (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hR : 0 < R) (ha : 2*R < maxRadius (c-d)) (r : ℕ) (K : Finset Site)
    (hk : ∀ z ∈ K, z-c ∉ box R ∧ z-d ∉ box R) :
    (∑ z ∈ K, lossWeight β c d r z) ≤
      4 * (infiniteBubble β - bubble (G β) r) *
        (infiniteBubble β - bubble (G β) R + nearBudget I R R) := by
  let f := fun u => if u ∈ box r then (0:ℝ) else G β u^2
  let e := 4 * (infiniteBubble β - bubble (G β) R + nearBudget I R R)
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
  have hl (z) (_ : z ∈ K) := lossTerm_summable hβ hs c d r z
  change (∑ z ∈ K, ∑' u, lossTerm β c d r z u) ≤ _
  rw [← Summable.tsum_finsetSum hl]
  refine le_trans ((summable_sum hl).tsum_le_tsum ?_ (hf.summable.mul_right e))
    ((hf.mul_right e).tsum_eq.trans (by unfold e; ring)).le
  intro u
  by_cases hu : u ∈ box r
  · simp [f,hu,lossTerm]
  simpa only [f,e,lossTerm,if_neg hu,mul_assoc,mul_sum] using
    mul_le_mul_of_nonneg_left (four_poles hβ hs hir hR ha K hk u) (sq_nonneg (G β u))

end
end IsingLattice.Charges
