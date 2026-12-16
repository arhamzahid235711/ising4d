import Ising4D.formal.WindowTotal

/-!
# Matching the two estimates with the same encounter price

Use the upper price only in the exterior transfer. For the replacement
by the earlier quartic response, keep the actual surviving mass intact
and use its bound by one. The resulting error is additive even when
the putative quartic amplitude is small.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Narrow PalmEstimate Depleted
open scoped Classical Topology

variable {C L M K t s : ℝ} {a b : Site}

def matchCost (C L M : ℝ) := L+C+span + span*(M+1+4*(C+3*span))

theorem matchCost_nonneg (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    0 ≤ matchCost C L M := by have := span_pos; unfold matchCost; positivity

theorem PriceResponse.step (h : PriceResponse C t s a b)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hreg : PriceRegion t s) (hr : PriceTime t s) (ht : B s ≤ span * B t)
    (hg : 0 ≤ U t ∧ U t ≤ 4)
    (he : K * B t * relative t ≤ √(B t))
    (hw : |windowPrice t s - g (betaC-t)| ≤ K*relative t / B t)
    (h₁ : |V s/V t - (1 - freeInteraction (betaC-s) a b ∅)| ≤ L*(√(B t))⁻¹)
    (h₂ : |g (betaC-s) - windowPrice t s * survivor t s a b| ≤ M*(√(B t))⁻¹ / B t) :
    Step (matchCost C L M) t s := by
  obtain ⟨hh,hd⟩ := price_match hr ht he hw
  have hs := span_pos
  have hB := zero_lt_one.trans_le hr.large
  have hδ := budget_majorant t s
  have hE : 0 ≤ budget t s := (by positivity : 0 ≤ (√(B t))⁻¹).trans hδ
  have hl := h₁.trans (mul_le_mul_of_nonneg_left hδ hL)
  have hm := ((le_div_iff₀ hB).mp h₂).trans (mul_le_mul_of_nonneg_left hδ hM)
  constructor
  · have h₃ : |freeInteraction (betaC-s) a b ∅ - loss t s| ≤ (C+span)*budget t s := by
      rw [add_mul]
      exact (abs_sub_le _ _ _).trans (add_le_add h.thermal hd)
    have h₄ : |V s / V t - 1 + loss t s| ≤ (L+C+span)*budget t s := by
      rw [show V s / V t - 1 + loss t s =
        (V s/V t - (1 - freeInteraction (betaC-s) a b ∅)) -
        (freeInteraction (betaC-s) a b ∅ - loss t s) by ring,add_assoc L,add_mul]
      exact (abs_sub _ _).trans (add_le_add hl h₃)
    exact h₄.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE)
  · have hz := survivor_cap hreg a b
    have h₃ : |survivor t s a b - (1 - 3*loss t s)| ≤ (C+3*span)*budget t s := by
      rw [add_mul,mul_assoc 3]
      refine (abs_sub_le _ (1-3*windowLoss t s) _).trans (add_le_add h.quartic ?_)
      rw [show 1 - 3*windowLoss t s - (1 - 3*loss t s) = -(3*(windowLoss t s - loss t s))
        by ring,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
      exact mul_le_mul_of_nonneg_left hd (by norm_num)
    have h₄ : B t * |g (betaC-s) - g (betaC-t) * survivor t s a b| ≤
        (M+1)*budget t s := by
      apply (mul_le_mul_of_nonneg_left
        (abs_sub_le _ (windowPrice t s * survivor t s a b) _) hB.le).trans
      rw [mul_add,add_mul M,one_mul,mul_comm (B t),← sub_mul,abs_mul,← mul_assoc]
      exact add_le_add hm ((mul_le_of_le_one_right (by positivity) hz).trans hh)
    have h₅ : B t * |g (betaC-s) - g (betaC-t)*(1-3*loss t s)| ≤
        (M+1+4*(C+3*span))*budget t s := by
      apply (mul_le_mul_of_nonneg_left
        (abs_sub_le _ (g (betaC-t)*survivor t s a b) _) hB.le).trans
      rw [mul_add,add_mul (M+1),← mul_sub,abs_mul,← mul_assoc,
        show B t * |g (betaC-t)| = U t by
          rw [← abs_of_pos hB,← abs_mul]; exact abs_of_nonneg hg.1,
        mul_assoc 4]
      exact add_le_add h₄ (mul_le_mul hg.2 h₃ (abs_nonneg _) (by norm_num))
    apply (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h₅ hs.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hE

end
end IsingLattice.Thermal.Physical
