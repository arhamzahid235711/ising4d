import Ising4D.formal.MarkTotals
import Ising4D.formal.TerminalRatio

/-!
# An explicit lower bound on the retained translated bubble

The far pole is shifted only on an outer band. The sliding gradient
cost is paid against the finite inverse-fourth sum there. The far
tail is bounded by the full spin row, and omitted marks are removed
only after the lower estimate on the entire band.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset
open scoped Classical

variable {β I ξ : ℝ} {a c d z : Site} {L J R P N n : ℕ}

theorem shift_square (hβ : β ∈ Set.Icc 0 betaC) (hir : InfraredMajorant β I)
    (ha : a ∈ box L) (hJ : 0 < J) (hsep : 4*L ≤ J) (hz : z ∉ box J) :
    G β z ^ 2 ≤ G β (z-a) * G β z +
      (gradientCost * L * I / J) * ((1+(maxRadius z:ℝ))^2)⁻¹ ^ 2 := by
  have hu := maxRadius_le.mpr ha
  have ht : J < maxRadius z := lt_of_not_ge (fun h => hz (maxRadius_le.mp h))
  have hv : (J:ℝ) ≤ 1+(maxRadius z:ℝ) := by
    have hh : (J:ℝ) ≤ maxRadius z := by exact_mod_cast ht.le
    linarith only [hh]
  have hf := Sliding.path_bound hβ.1 hβ.2 (x := a) (z := z) (by omega)
  have hc := mul_le_mul_of_nonneg_right
    (show (l1 a:ℝ) ≤ 4*(L:ℝ) by exact_mod_cast l1_le_of_mem_box ha) Sliding.unitCost_pos.le
  have hd : |G β (z-a)-G β z| * (1+(maxRadius z:ℝ))^3 ≤ gradientCost * L := by
    unfold gradientCost
    linarith only [hf,hc]
  have hg := G_nonneg hβ.1 z
  have hC := gradientCost_pos
  have hh := mul_le_mul hd (hir z) (mul_nonneg hg (sq_nonneg _)) (by positivity)
  have he := mul_le_mul_of_nonneg_left hv (show 0 ≤
    |G β (z-a)-G β z| * G β z * (1+(maxRadius z:ℝ))^4 by positivity)
  have hw := mul_le_mul_of_nonneg_right (neg_le_abs (G β (z-a)-G β z))
    (show 0 ≤ G β z * (1+(maxRadius z:ℝ))^4 * J by positivity)
  have hm : (G β z ^ 2 - G β (z-a)*G β z) * ((1+(maxRadius z:ℝ))^2)^2 * J ≤
      gradientCost * L * I := by linarith only [he,hw,hh]
  rw [← sub_le_iff_le_add',inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  exact hm

theorem band_lower (hβ : β ∈ Set.Icc 0 betaC) (hir : InfraredMajorant β I)
    (ha : a ∈ box L) (hJ : 0 < J) (hsep : 4*L ≤ J) (hN : J ≤ N) (hn : N ≤ 2^n) :
    bubble (G β) N - bubble (G β) J ≤ poles β a (radialBand J N) +
      (gradientCost * L * I / J) * (81 + 625*(n:ℝ)) := by
  have he : bubble (G β) N - bubble (G β) J =
      ∑ z ∈ radialBand J N, G β z ^ 2 := by
    rw [sub_eq_iff_eq_add,bubble,bubble]
    exact (sum_sdiff (box_mono hN)).symm
  have hs : radialBand J N ⊆ box (2^n) := sdiff_subset.trans (box_mono hn)
  have ht := (sum_le_sum_of_subset_of_nonneg hs
    (f := fun z => ((1+(maxRadius z:ℝ))^2)⁻¹ ^ 2) (fun _ _ _ => sq_nonneg _)).trans
      (inverse_dyadic n)
  have hi := zero_le_one.trans (hir.one_le hβ.1)
  have hg := gradientCost_pos
  rw [he,poles]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hz => shift_square hβ hir ha hJ hsep (mem_sdiff.mp hz).2

def poleError (β I ξ : ℝ) (R P N n L J : ℕ) (b : ℝ) :=
  |bubble (G β) J - b| + I*chi β/(N:ℝ)^2 +
    (gradientCost * L * I / J) * (81 + 625*(n:ℝ)) + badCost β I ξ R P N n

theorem MarkRegion.retained_lower (h : MarkRegion ξ c d R P N n)
    (hβ : β ∈ Set.Icc 0 betaC) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (ha : c-d ∈ box L) (hJ : 0 < J) (hsep : 4*L ≤ J) (hN : J ≤ N)
    {S : Finset Site} (hS : (box N).map (shift d) ⊆ S) (b : ℝ) :
    infiniteBubble β - b - poleError β I ξ R P N n L J b ≤
      ∑ z : S, retainedPole β ξ c d R N z.val := by
  have ht : infiniteBubble β - bubble (G β) N ≤ I*chi β/(N:ℝ)^2 := by
    rw [le_div_iff₀ (by have := h.outer; positivity),mul_comm]
    exact hir.tail hβ.1 hs N
  have hv : radialBand J N ⊆ S.map (Equiv.subRight d).toEmbedding := by
    intro z hz
    have hh : z+d ∈ S := hS (mem_map.mpr ⟨z,(mem_sdiff.mp hz).1,rfl⟩)
    exact mem_map.mpr ⟨z+d,hh,add_sub_cancel_right z d⟩
  have hu : poles β (c-d) (radialBand J N) ≤ ∑ z ∈ S, poleWeight β c d z := by
    rw [pole_translation]
    exact sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ =>
      mul_nonneg (G_nonneg hβ.1 _) (G_nonneg hβ.1 _))
  have hp : (∑ z ∈ S, poleWeight β c d z) =
      (∑ z : S, retainedPole β ξ c d R N z.val) +
      ∑ z : S, excludedPole β ξ c d R N z.val := by
    rw [← sum_add_distrib,← sum_attach S (poleWeight β c d)]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : admissible β ξ c d R N z.val <;> simp [retainedPole,excludedPole,hz]
  unfold poleError
  linarith only [ht,hu,hp,h.sum_excluded hβ.1 hs hir S,band_lower hβ hir ha hJ hsep hN h.cover,
    le_abs_self (bubble (G β) J - b)]

end
end IsingLattice.Charges
