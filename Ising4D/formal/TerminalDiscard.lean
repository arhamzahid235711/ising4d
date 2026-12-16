import Ising4D.formal.MarkMajorant
import Ising4D.formal.MomentRadius
import Ising4D.formal.SharpMoment

/-!
# Discarding a terminal uniformly in the mark

A near terminal uses only the infrared bound. For a weak terminal
use the inverse fourth-power sum inside the outer cutoff. For a far
terminal use the second moment bounded by weighted first exit. The
moment here is prior to the endpoint comparison.
-/

namespace IsingLattice.Charges
noncomputable section
open FreeEndpoint Finset
open scoped Classical

variable {β ξ I : ℝ} {R N n : ℕ}

theorem weak_terminal (hξ : 0 ≤ ξ) (hn : N ≤ 2^n) (K : Finset Site)
    (hk : ∀ x ∈ K, x ∈ box N ∧ ¬adequate β ξ x) :
    ∑ x ∈ K, G β x ≤ ξ * (1+(N:ℝ))^2 * (81 + 625*(n:ℝ)) := by
  have hsub : K ⊆ box (2^n) := fun x hx => box_mono hn (hk x hx).1
  have h := (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun x => ((1+(maxRadius x:ℝ))^2)⁻¹ ^ 2)
    (fun _ _ _ => sq_nonneg _)).trans (inverse_dyadic n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hn' := maxRadius_le.mpr (hk x hx).1
  have hu : G β x * (1+(maxRadius x:ℝ))^2 ≤ ξ := (lt_of_not_ge (hk x hx).2).le
  have hN : (1+(maxRadius x:ℝ))^2 ≤ (1+(N:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr hn')) 2
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),sq ( (1+(maxRadius x:ℝ))^2 ),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hN hξ)

theorem far_terminal (hβ : 0 ≤ β) (hs : Summable (G β)) (K : Finset Site)
    (hk : ∀ x ∈ K, x ∉ box N) :
    ∑ x ∈ K, G β x ≤ (4 * axialMoment 0 2 β) / ((N:ℝ)+1)^2 := by
  have h := Endpoint.even_sum 0 hβ hs 2
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine le_trans (sum_le_sum ?_) ((h.summable.sum_le_tsum K (fun x _ =>
    mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (G_nonneg hβ _))).trans_eq h.tsum_eq)
  intro x hx
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Endpoint.even_outside (hk x hx) even_two) (G_nonneg hβ _)

def terminalCost (β I ξ : ℝ) (R N n : ℕ) :=
  ((I * (1+40*(R:ℝ)*(R+1)) + ξ * (1+(N:ℝ))^2 * (81 + 625*(n:ℝ))) +
    (4 * axialMoment 0 2 β) / ((N:ℝ)+1)^2) / chi β

theorem terminal_discard (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hξ : 0 ≤ ξ) (hn : N ≤ 2^n) (K : Finset Site) (hk : ∀ x ∈ K, ¬eligible β ξ R N x) :
    ∑ x ∈ K, spinLaw β x ≤ terminalCost β I ξ R N n := by
  let A := K.filter fun x => x ∈ box N
  let D := A.filter fun x => x ∈ box R
  have ha : A ⊆ K := filter_subset _ _
  have hd : D ⊆ A := filter_subset _ _
  have hnear := (sum_le_sum_of_subset_of_nonneg
    (show D ⊆ box R from fun _ h => (mem_filter.mp h).2)
    (f := G β) (fun _ _ _ => G_nonneg hβ _)).trans (infrared_box hβ hir R)
  have hweak := weak_terminal (β := β) hξ hn (A \ D) (fun x hx => by
    obtain ⟨hA,hD⟩ := mem_sdiff.mp hx
    obtain ⟨hK,hN⟩ := mem_filter.mp hA
    exact ⟨hN,fun he => hk x hK ⟨mem_sdiff.mpr ⟨hN,fun h => hD (mem_filter.mpr ⟨hA,h⟩)⟩,he⟩⟩)
  have hfar := far_terminal hβ hs (N := N) (K \ A) (fun x hx h =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  unfold spinLaw terminalCost
  rw [show (∑ x ∈ K, G β x / chi β) = (∑ x ∈ K, G β x) / chi β by
    simp only [div_eq_mul_inv,← sum_mul],← sum_sdiff ha,← sum_sdiff hd]
  exact div_le_div_of_nonneg_right (by linarith only [hnear,hweak,hfar]) (chi_pos hβ hs).le

theorem terminal_at (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hξ : 0 ≤ ξ) (hn : N ≤ 2^n) (S : Finset Site) (z : S) :
    ∑ x : S, (if ¬eligible β ξ R N (x.val-z.val) then spinLaw β (x.val-z.val) else 0) ≤
      terminalCost β I ξ R N n := by
  let i := (embedSites S).trans (Equiv.subRight z.val).toEmbedding
  let A := univ.filter (fun x : S => ¬eligible β ξ R N (x.val-z.val))
  have h := terminal_discard (R := R) hβ hs hir hξ hn (A.map i) (fun _ hx => by
    obtain ⟨x,ha,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp ha).2)
  rw [sum_map] at h
  rw [← sum_filter]
  exact h

/-- A computable tail budget from any sharp-length witness, even if
nothing yet bounds the ratio of the second moment to χ². -/
theorem terminalCost_le (hβ : 0 ≤ β) (hs : Summable (G β)) {S : Finset Site} {k : ℕ}
    (hw : SharpSet β k S) :
    terminalCost β I ξ R N n ≤
      (I * (1+40*(R:ℝ)*(R+1)) + ξ * (1+(N:ℝ))^2 * (81 + 625*(n:ℝ))) / chi β +
        304 * (2*(k:ℝ)+1)^2 / ((N:ℝ)+1)^2 := by
  have hM : axialMoment 0 2 β ≤ 76 * (2*(k:ℝ)+1)^2 * chi β := by
    simpa only [show (4+2*((5:ℝ)+1)^2)=76 by norm_num]
      using hw.moment hβ 0 even_two (by norm_num : (0:ℝ)<5) (by norm_num)
  rw [terminalCost,add_div]
  refine add_le_add le_rfl ?_
  rw [div_le_iff₀ (chi_pos hβ hs),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hM]) (sq_nonneg _)

end
end IsingLattice.Charges
