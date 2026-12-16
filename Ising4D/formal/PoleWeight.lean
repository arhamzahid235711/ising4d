import Ising4D.formal.PoleRetained

/-!
# Retained and discarded pole weights

The admissible set is defined in the original lattice coordinates.
Both roots must give admissible legs to the same mark. All estimates
are on arbitrary finite subsets so they apply before and after taking
the free volume limit.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset
open scoped Classical

variable {β I ξ : ℝ} {c d z : Site} {r R P N n : ℕ}

def poleWeight (β : ℝ) (c d z : Site) : ℝ := G β (z-c) * G β (z-d)

def lossWeight (β : ℝ) (c d : Site) (r : ℕ) (z : Site) : ℝ :=
  ∑' u : Site, if u ∈ box r then 0 else
    G β u ^ 2 * (G β (z-c) + G β (z+u-c)) * (G β (z-d) + G β (z+u-d))

def admissible (β ξ : ℝ) (c d : Site) (R N : ℕ) (z : Site) : Prop :=
  eligible β ξ R N (c-z) ∧ eligible β ξ R N (d-z)

def badCost (β I ξ : ℝ) (R P N n : ℕ) : ℝ :=
  2 * ((nearBudget I R P + I/(N:ℝ)^2*chi β) +
    ξ/2 * (81 + 625*(n:ℝ) + infiniteBubble β))

theorem pole_nonneg (hβ : 0 ≤ β) (c d z : Site) : 0 ≤ poleWeight β c d z :=
  mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _)

theorem pole_comm (β : ℝ) (c d z : Site) :
    poleWeight β c d z = poleWeight β d c z := mul_comm _ _

theorem pole_translation (β : ℝ) (c d : Site) (K : Finset Site) :
    (∑ z ∈ K, poleWeight β c d z) =
      poles β (c-d) (K.map (Equiv.subRight d).toEmbedding) := by
  rw [poles,sum_map]
  exact sum_congr rfl fun z _ => by simp [poleWeight]

theorem eligible_far (h : eligible β ξ R N (c-z)) : z-c ∉ box R := by
  have hn := (mem_sdiff.mp h.1).2
  rwa [← maxRadius_le,maxRadius_symm,maxRadius_le]

theorem admissible.far (h : admissible β ξ c d R N z) : z-c ∉ box R ∧ z-d ∉ box R :=
  ⟨eligible_far h.1,eligible_far h.2⟩

theorem square_shift (hβ : 0 ≤ β) (hs : Summable (G β)) (K : Finset Site)
    (hk : ∀ z ∈ K, z-c ∉ box R) :
    (∑ z ∈ K, G β (z-c)^2) ≤ infiniteBubble β - bubble (G β) R := by
  have h := squared_outside hβ hs (K.map (Equiv.subRight c).toEmbedding) (r := R)
    (fun x hx => by obtain ⟨y,hy,rfl⟩ := mem_map.mp hx; exact hk y hy)
  rw [sum_map] at h
  exact h

theorem sum_pole (hβ : 0 ≤ β) (hs : Summable (G β)) (K : Finset Site)
    (hk : ∀ z ∈ K, z-c ∉ box R ∧ z-d ∉ box R) :
    (∑ z ∈ K, poleWeight β c d z) ≤ infiniteBubble β - bubble (G β) R := by
  have ht : 2 * ∑ z ∈ K, poleWeight β c d z ≤
      (∑ z ∈ K, G β (z-c)^2) + ∑ z ∈ K, G β (z-d)^2 := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    unfold poleWeight
    linarith only [sq_nonneg (G β (z-c) - G β (z-d))]
  linarith only [ht,square_shift hβ hs K (fun z hz => (hk z hz).1),
    square_shift hβ hs K (fun z hz => (hk z hz).2)]

theorem sum_bad_one (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hp : 0 < P) (ha : R+P < maxRadius (c-d))
    (hN : 0 < N) (hn : N ≤ 2^n) (hξ : 0 ≤ ξ)
    (K : Finset Site) (hk : ∀ z ∈ K, ¬eligible β ξ R N (c-z)) :
    (∑ z ∈ K, poleWeight β c d z) ≤
      (nearBudget I R P + I/(N:ℝ)^2*chi β) + ξ/2 * (81 + 625*(n:ℝ) + infiniteBubble β) := by
  have hc := (discard_near hβ hir hp ha).turn hβ
  have hf := (discard_far hβ hs hir (c-d) hN).turn hβ
  have hw := discard_weak hβ hs hξ (c-d) hn
  rw [pole_translation]
  apply ((hc.join hf).join hw)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
  change ((c-d-(z-d) ∈ box R ∨ c-d-(z-d) ∉ box N) ∨
    z-d-(c-d) ∈ box N ∧ G β (z-d-(c-d)) * (1+(maxRadius (z-d-(c-d)):ℝ))^2 < ξ)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  by_cases he : c-z ∈ box R
  · exact Or.inl (Or.inl he)
  by_cases hx : c-z ∈ box N
  · right
    have h : ¬adequate β ξ (z-c) :=
      fun h => hk z hz ⟨mem_sdiff.mpr ⟨hx,he⟩,(adequate_turn hβ z).mp h⟩
    exact ⟨by rwa [← maxRadius_le,maxRadius_symm,maxRadius_le],lt_of_not_ge h⟩
  exact Or.inl (Or.inr hx)

theorem sum_bad (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hp : 0 < P) (ha : R+P < maxRadius (c-d))
    (hN : 0 < N) (hn : N ≤ 2^n) (hξ : 0 ≤ ξ)
    (K : Finset Site) (hk : ∀ z ∈ K, ¬admissible β ξ c d R N z) :
    (∑ z ∈ K, poleWeight β c d z) ≤ badCost β I ξ R P N n := by
  let T := K.filter fun z => ¬eligible β ξ R N (c-z)
  have hs' : T ⊆ K := filter_subset _ _
  have hu := sum_bad_one hβ hs hir hp ha hN hn hξ T (fun _ h => (mem_filter.mp h).2)
  rw [maxRadius_symm] at ha
  have hv := sum_bad_one hβ hs hir hp ha hN hn hξ (K \ T) fun z hz hd =>
    hk z (mem_sdiff.mp hz).1 ⟨by_contra (fun hc =>
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hc⟩)),hd⟩
  simp_rw [pole_comm β d c] at hv
  rw [← sum_sdiff hs',badCost,two_mul]
  exact add_le_add hv hu

end
end IsingLattice.Charges
