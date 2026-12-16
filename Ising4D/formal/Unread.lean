import Ising4D.formal.FreeEndpoint
import Ising4D.formal.InfraredShell

/-!
# Endpoint labels lost at a finite observation radius

A current starting at height at most N reveals its endpoint whenever
that endpoint has height greater than N+1. The contribution of all
other labels is bounded here using the homogeneous infrared envelope.
No lower bound on the finite total mass enters this argument.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Detector FreeEndpoint Finset

variable {β C : ℝ}

/-- The ball can be shifted and intersected with any finite volume. -/
theorem infrared_finite (hβ : 0 ≤ β) (hIR : InfraredMajorant β C)
    (S : Finset Site) (a : S) (P : Finset S) (R : ℕ)
    (hP : ∀ v ∈ P, spinDistance S a v ≤ R) :
    (∑ x ∈ P, correlation (spinGraph S) (fun _ => β) (pair a x)) ≤
      C * (1+40*(R : ℝ)*((R : ℝ)+1)) := by
  let f : S ↪ Site := ⟨fun v => v.val-a.val, fun _ _ h => Subtype.ext (sub_left_injective h)⟩
  have hp : P.map f ⊆ box R := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact maxRadius_le.mp (hP v hv)
  calc
    _ ≤ ∑ x ∈ P.map f, G β x := by
      rw [sum_map]
      apply sum_le_sum
      intro x _
      rw [← finiteCorr_embed_pair]
      exact finiteCorr_pair_le S hβ le_rfl _ _
    _ ≤ ∑ x ∈ box R, G β x :=
      sum_le_sum_of_subset_of_nonneg hp fun x _ _ => G_nonneg hβ x
    _ ≤ _ := infrared_box hβ hIR R

/-- Both endpoint distributions use the same full-lattice normaliser. -/
def nearCost (β C : ℝ) (N : ℕ) : ℝ :=
  let R : ℝ := ↑(2*N+1 : ℕ)
  C * (1+40*R*(R+1)) / chi β

theorem nearRow_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β C)
    (S : Finset Site) (a : S) (N : ℕ) (ha : spinRadius S a ≤ N) :
    nearRow (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a N ≤ nearCost β C N := by
  rw [nearRow,← sum_filter,← mul_sum,nearCost,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (chi_pos hβ hs).le)
  refine infrared_finite hβ hIR S a _ _ fun v hv => ?_
  have hx := (mem_filter.mp hv).2
  have ht := maxRadius_triangle a.val 0 v.val
  rw [zero_sub,maxRadius_neg,sub_zero] at ht
  unfold spinRadius at ha hx
  unfold spinDistance
  omega

theorem unread_cost (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β C)
    (S : Finset Site) (a b : S) (N : ℕ) (ha : spinRadius S a ≤ N) (hb : spinRadius S b ≤ N) :
    unread (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a b N ≤
      2 * nearCost β C N := by
  have hn (u : S) : 0 ≤ nearRow (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ u N := by
    apply sum_nonneg
    intro x _
    split
    · exact mul_nonneg (inv_nonneg.mpr (chi_pos hβ hs).le)
        (correlation_nonneg _ _ _ fun _ => hβ)
    · exact le_rfl
  rw [two_mul]
  exact (unread_bound _ _ _ _ a b (fun _ => hβ) N).trans (add_le_add
    ((mul_le_of_le_one_right (hn a) (row_bound hβ hs S b)).trans (nearRow_bound hβ hs hIR S a N ha))
    ((mul_le_of_le_one_left (hn b) (row_bound hβ hs S a)).trans (nearRow_bound hβ hs hIR S b N hb)))

end
end IsingLattice
