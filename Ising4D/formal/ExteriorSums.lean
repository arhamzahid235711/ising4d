import Ising4D.formal.ExteriorMark
import Ising4D.formal.MarkTotals

/-!
# The restricted hit sum with two displaced poles

Use both ends of the annular support before applying Cauchy's
inequality. Extending the positive sum to infinity here would lose
the short-interval estimate in a wide temperature window.
-/

namespace IsingLattice.Gest
noncomputable section
open Finset Charges
open scoped Classical

variable {β I ξ : ℝ} {a b : Site} {L D r R A N : ℕ}

theorem pole_interval (β : ℝ) (K : Finset Site) (h : R ≤ A)
    (hk : ∀ z ∈ K, (z-a ∉ box R ∧ z-a ∈ box A) ∧ (z-b ∉ box R ∧ z-b ∈ box A)) :
    (∑ z ∈ K, poleWeight β a b z) ≤ bubble (G β) A - bubble (G β) R := by
  have hp (x : Site) (hx : ∀ z ∈ K, z-x ∉ box R ∧ z-x ∈ box A) :
      (∑ z ∈ K, G β (z-x)^2) ≤ bubble (G β) A - bubble (G β) R := by
    have ht := squared_band (K.map (Equiv.subRight x).toEmbedding)
      (fun z hz => by obtain ⟨w,hw,rfl⟩ := mem_map.mp hz; exact hx w hw) h β
    rw [sum_map] at ht
    exact ht
  have he : 2 * ∑ z ∈ K, poleWeight β a b z ≤
      (∑ z ∈ K, G β (z-a)^2) + ∑ z ∈ K, G β (z-b)^2 := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    unfold poleWeight
    linarith only [sq_nonneg (G β (z-a)-G β (z-b))]
  linarith only [he,hp a (fun z hz => (hk z hz).1),hp b (fun z hz => (hk z hz).2)]

theorem pole_full (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) (K : Finset Site) :
    (∑ z ∈ K, poleWeight β a b z) ≤ infiniteBubble β := by
  have hp (x : Site) : (∑ z ∈ K, G β (z-x)^2) ≤ infiniteBubble β := by
    have hh := (G_sq_summable hβ hs).sum_le_tsum (K.map (Equiv.subRight x).toEmbedding)
      (fun _ _ => sq_nonneg _)
    rw [sum_map] at hh
    exact hh
  have he : 2 * ∑ z ∈ K, poleWeight β a b z ≤
      (∑ z ∈ K, G β (z-a)^2) + ∑ z ∈ K, G β (z-b)^2 := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    unfold poleWeight
    linarith only [sq_nonneg (G β (z-a)-G β (z-b))]
  linarith only [he,hp a,hp b]

def boundary (I : ℝ) (L D r : ℕ) : ℝ :=
  1000*(r:ℝ)*(L:ℝ)^3 * (I/(D:ℝ)^2)^2

theorem pole_boundary (hβ : 0 ≤ β) (hir : InfraredMajorant β I)
    (hd : 0 < D) (hr : r ≤ L) (ha : maxRadius a + D ≤ L) (hb : maxRadius b + D ≤ L)
    (K : Finset Site) (hk : ∀ z ∈ K, z ∈ radialBand L (L+r)) :
    (∑ z ∈ K, poleWeight β a b z) ≤ boundary I L D r := by
  have hI := zero_le_one.trans (hir.one_le hβ)
  have hc := (Nat.cast_le.mpr (card_le_card (show K ⊆ radialBand L (L+r) from
    fun _ he => hk _ he))).trans (PalmEstimate.band_card (by omega) hr)
  have hG (z : Site) (hz : z ∈ K) (x : Site) (hx : maxRadius x + D ≤ L) :
      G β (z-x) ≤ I/(D:ℝ)^2 := by
    have ht := maxRadius_triangle 0 x z
    rw [sub_zero,sub_zero] at ht
    have hl := (mem_sdiff.mp (hk z hz)).2
    rw [← maxRadius_le] at hl
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hir.outside hβ (fun h => by have := maxRadius_le.mpr h; omega)
  calc
    _ ≤ ∑ _z ∈ K, (I/(D:ℝ)^2)^2 := by
      refine sum_le_sum fun z hz => ?_
      rw [sq (I/_)]
      exact mul_le_mul (hG z hz a ha) (hG z hz b hb) (G_nonneg hβ _) (by positivity)
    _ = (K.card:ℝ)*(I/(D:ℝ)^2)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem shifted_inner {x z : Site} {n : ℕ} (hx : maxRadius x + L ≤ n)
    (hz : maxRadius z ≤ L) : z-x ∈ box n := by
  have ht := maxRadius_triangle x 0 z
  rw [zero_sub,maxRadius_neg,sub_zero] at ht
  exact maxRadius_le.mp (by omega)

theorem pole_retained (β ξ : ℝ) (R N : ℕ) (K : Finset Site)
    (ha : maxRadius a + L ≤ A) (hb : maxRadius b + L ≤ A)
    (hr : R ≤ A) (hk : ∀ z ∈ K, maxRadius z ≤ L) :
    (∑ z ∈ K, retainedPole β ξ a b R N z) ≤ bubble (G β) A - bubble (G β) R := by
  unfold retainedPole
  rw [← sum_filter]
  refine pole_interval _ _ hr ?_
  intro z hz
  have ht := (mem_filter.mp hz).2.far
  have hu := hk _ (mem_filter.mp hz).1
  exact ⟨⟨ht.1,shifted_inner ha hu⟩,ht.2,shifted_inner hb hu⟩

end
end IsingLattice.Gest
