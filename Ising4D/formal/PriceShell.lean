import Ising4D.formal.PriceQ
import Ising4D.formal.PoleWeight

/-!
# Summation of retained and discarded prices at neighbouring roots

Both roots use the same retained set. The boundary loss is estimated
on its actual thickness. All losses involving a weak or distant leg
are paid before using any inverse-intersection estimate.
-/

namespace IsingLattice

noncomputable section

open Finset Charges
open scoped Classical

variable {γ I ξ δ : ℝ} {l p N A i : ℕ} {e : Site}

theorem pairTail_bubble (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (a b : Site) (ha : maxRadius a + p ≤ l) (hb : maxRadius b + p ≤ l) :
    pairTail γ a b l ≤ infiniteBubble γ - bubble (G γ) p := by
  apply (pairRange_summable hγ hs a b _).tsum_le_of_sum_le
  intro K
  simp only [Set.mem_setOf_eq,← sum_filter]
  have hf (x : Site) (hx : maxRadius x + p ≤ l) (z : Site)
      (hz : z ∈ K.filter (fun z => l < maxRadius z)) : z-x ∉ box p := by
    have hz' : l < maxRadius z := (mem_filter.mp hz).2
    have hu := maxRadius_triangle 0 x z
    rw [sub_zero,sub_zero] at hu
    rw [← maxRadius_le]
    omega
  refine le_trans (le_of_eq ?_) (sum_pole hγ hs _ (fun z hz => ⟨hf a ha z hz,hf b hb z hz⟩))
  rw [sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : l < maxRadius z
  · exact (if_pos hz).trans (if_pos hz).symm
  · exact (if_neg hz).trans (if_neg hz).symm

theorem pairRange_of_discard (hγ : 0 ≤ γ) (hs : Summable (G γ)) (V : Set Site)
    (h : Discard γ e (fun z => z ∈ V) δ) : pairRange γ 0 e V ≤ δ := by
  apply (pairRange_summable hγ hs 0 e V).tsum_le_of_sum_le
  intro K
  rw [← sum_filter]
  apply le_trans _ (h (K.filter (fun z => z ∈ V)) (fun _ hz => (mem_filter.mp hz).2))
  apply le_of_eq
  exact sum_congr rfl fun z _ => by rw [pairLeg,sub_zero,mul_comm]

def priceSet (γ ξ : ℝ) (e : Site) (l N A : ℕ) : Finset Site :=
  (radialBand (l+N) A).filter fun z =>
    z-e ∈ box A ∧ adequate γ ξ z ∧ adequate γ ξ (z-e)

theorem priceSet_far {z : Site} (hz : z ∈ priceSet γ ξ e l N A) :
    l+N < maxRadius z :=
  lt_of_not_ge fun h => (mem_sdiff.mp (mem_filter.mp hz).1).2 (maxRadius_le.mp h)

theorem priceSet_eligible {z : Site} (hz : z ∈ priceSet γ ξ e l N A)
    (hp : maxRadius e + p ≤ l) :
    eligible γ ξ p A z ∧ eligible γ ξ p A (z-e) := by
  have hf := priceSet_far hz
  have hu := maxRadius_triangle 0 e z
  rw [sub_zero,sub_zero] at hu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_filter.mp hz
  exact ⟨⟨mem_sdiff.mpr ⟨(mem_sdiff.mp h₁).1,by rw [← maxRadius_le]; omega⟩,h₃⟩,
    ⟨mem_sdiff.mpr ⟨h₂,by rw [← maxRadius_le]; omega⟩,h₄⟩⟩

def priceDiscard (γ I ξ : ℝ) (l p N A i : ℕ) : ℝ :=
  1000*(N:ℝ)*(l:ℝ)^3*(I/(p:ℝ)^2)^2 +
    (2*(I/(A:ℝ)^2*chi γ) + ξ*(81+625*(i:ℝ)+infiniteBubble γ))

theorem pairReject_shell (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (hir : InfraredMajorant γ I) (hξ : 0 ≤ ξ)
    (hp : 0 < p) (he : maxRadius e + p ≤ l) (hn : N ≤ l)
    (ha : 0 < A) (hi : A ≤ 2^i) :
    pairReject γ 0 e l (priceSet γ ξ e l N A) ≤ priceDiscard γ I ξ l p N A i := by
  have ht := discard_strip hγ hir hp hn he
  have hf := discard_far hγ hs hir e ha
  have hw := discard_weak hγ hs hξ e hi
  have hb := ht.join ((hf.join (hf.turn hγ)).join (hw.join (hw.turn hγ)))
  apply pairRange_of_discard hγ hs
  intro K hk
  refine le_trans (hb K ?_) (le_of_eq (by unfold priceDiscard; ring))
  intro z hz
  have hx := hk z hz
  have hd : l < maxRadius z := hx.1
  by_cases h₁ : z ∈ box (l+N)
  · exact Or.inl (mem_sdiff.mpr ⟨h₁,fun h => not_le.mpr hd (maxRadius_le.mpr h)⟩)
  right
  by_cases h₂ : z ∈ box A
  · by_cases h₃ : z-e ∈ box A
    · right
      by_cases h₄ : adequate γ ξ (z-e)
      · right
        have h₅ : ¬adequate γ ξ z := fun h =>
          hx.2 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₂,h₁⟩,h₃,h,h₄⟩)
        rw [show e-z-e = -z by abel,G_neg hγ,maxRadius_neg]
        exact ⟨by rwa [← maxRadius_le,maxRadius_neg,maxRadius_le],lt_of_not_ge h₅⟩
      exact Or.inl ⟨h₃,lt_of_not_ge h₄⟩
    exact Or.inl (Or.inr (by rwa [← maxRadius_le,maxRadius_symm,maxRadius_le]))
  exact Or.inl (Or.inl h₂)

end
end IsingLattice
