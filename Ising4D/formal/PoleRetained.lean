import Ising4D.formal.PoleCut
import Ising4D.formal.OrderedUpper

/-!
# A common finite set of eligible marks for the ordered proof

The deletion cutoff is W+r. The boundary strip W<|z|≤W+r is
removed. All remaining marks inside the cutoff have their whole
local r-box inside it. The admissible endpoint rule has just an
annular range and a lower bound on the original full correlation.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset
open scoped Classical

variable {β I ξ : ℝ} {a : Site} {r R N L W D P n : ℕ}

def adequate (β ξ : ℝ) (x : Site) : Prop :=
  ξ ≤ G β x * (1+(maxRadius x:ℝ))^2

def eligible (β ξ : ℝ) (R N : ℕ) (x : Site) : Prop :=
  x ∈ radialBand R N ∧ adequate β ξ x

def kept (β ξ : ℝ) (a : Site) (R N W r : ℕ) : Finset Site :=
  (radialBand R N).filter fun z => eligible β ξ R N (a-z) ∧ z ∉ radialBand W (W+r)

def discardCost (β I ξ : ℝ) (R P N W r D n : ℕ) : ℝ :=
  ((nearBudget I R P + nearBudget I R P) + (I/(N:ℝ)^2*chi β + I/(N:ℝ)^2*chi β)) +
    (1000*(r:ℝ)*(W:ℝ)^3 * (I/(D:ℝ)^2)^2 +
      ξ/2 * (81 + 625*(n:ℝ) + infiniteBubble β))

theorem adequate_turn (hβ : 0 ≤ β) (z : Site) :
    adequate β ξ (z-a) ↔ adequate β ξ (a-z) := by
  rw [adequate,adequate,maxRadius_symm z a,← neg_sub z a,G_neg hβ]

theorem eligible_ne {x : Site} (h : eligible β ξ R N x) : x ≠ 0 := by
  intro he
  exact (mem_sdiff.mp h.1).2 (he ▸ zero_mem_box _)

theorem discarded (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hp : 0 < P) (ha : R+P < maxRadius a) (hd : 0 < D) (hr : r ≤ W)
    (hl : maxRadius a + D ≤ W) (hN : 0 < N) (hn : N ≤ 2^n) (hξ : 0 ≤ ξ)
    (K : Finset Site) (hk : Disjoint K (kept β ξ a R N W r)) :
    poles β a K ≤ discardCost β I ξ R P N W r D n := by
  have hc := discard_near hβ hir hp ha
  have hf := discard_far hβ hs hir a hN
  have he := (hc.join (hc.turn hβ)).join (hf.join (hf.turn hβ))
  have hb := (discard_strip hβ hir hd hr hl).join (discard_weak hβ hs hξ a hn)
  apply (he.join hb) K
  intro z hz
  by_contra! h
  have hu : z ∈ radialBand R N := mem_sdiff.mpr ⟨h.1.2.1,h.1.1.1⟩
  have hv : a-z ∈ radialBand R N := mem_sdiff.mpr ⟨h.1.2.2,h.1.1.2⟩
  have hw : z-a ∈ box N := by
    have ht := radialBand_neg R N (a-z) hv
    rw [neg_sub] at ht
    exact (mem_sdiff.mp ht).1
  have hy : adequate β ξ (a-z) := (adequate_turn hβ z).mp (h.2.2 hw)
  exact disjoint_left.mp hk hz (mem_filter.mpr ⟨hu,⟨hv,hy⟩,h.2.1⟩)

theorem retained_of_upper (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hp : 0 < P) (ha : R+P < maxRadius a) (hd : 0 < D) (hr : r ≤ W)
    (hl : L + D ≤ W) (ha' : a ∈ box L)
    (hN : 0 < N) (hn : N ≤ 2^n) (hξ : 0 ≤ ξ) {V : Set Site → ℝ}
    (hv : ∀ x, eligible β ξ R N x → ChargeUpper β x r V) :
    Retained β a (kept β ξ a R N W r) (radialBand R N) V r L R (W+r)
      (discardCost β I ξ R P N W r D n) := by
  refine ⟨ha',?_,?_,?_,?_,discarded hβ hs hir hp ha hd hr
    ((Nat.add_le_add_right (maxRadius_le.mpr ha') _).trans hl) hN hn hξ⟩
  · intro z hz
    obtain ⟨h1,h2,_⟩ := mem_filter.mp hz
    have ht := radialBand_neg R N (a-z) h2.1
    rw [neg_sub] at ht
    exact ⟨(mem_sdiff.mp h1).2,(mem_sdiff.mp ht).2⟩
  · intro z hz h
    have hw : z ∈ box W := by
      by_contra hh
      exact (mem_filter.mp hz).2.2 (mem_sdiff.mpr ⟨h,hh⟩)
    exact Nat.add_le_add_right (maxRadius_le.mpr hw) r
  · exact fun z hz => radialBand_neg _ _ _ (mem_filter.mp hz).1
  · exact fun z hz => hv _ (mem_filter.mp hz).2.1

end
end IsingLattice.Charges
