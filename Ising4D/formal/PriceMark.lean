import Ising4D.formal.PriceLaw
import Ising4D.formal.HitSquare

/-!
# Marking a loss only once

Each hit is counted with the reciprocal number of common sites in
the designated region. The first component determines the graph of
the second component even after a common site has been chosen.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset ConnectedHit Simultaneous Ordered HitSquare
open scoped Classical

variable {E V : Type*} [Fintype V]

theorem mark_between (K Q T : Set V) :
    (∑ v ∈ T.toFinset, seen K v * (seen Q v * price (K ∩ T) Q)) =
      flag (K ∩ T) Q := by
  rw [← mark_total]
  symm
  have he := sum_subset (subset_univ T.toFinset)
    (f := fun v => seen (K ∩ T) v * seen Q v * price (K ∩ T) Q) (by
      intro v _ hv
      simp at hv
      simp [seen,hv])
  apply he.symm.trans
  refine sum_congr rfl fun v hv => ?_
  have ht := Set.mem_toFinset.mp hv
  simp [seen,ht,mul_assoc]

theorem mark_side (K P : Set V) :
    (∑ v ∈ P.toFinset, seen K v * price K P) = flag P K := by
  rw [flag_symm,← mark_total]
  symm
  have he := sum_subset (subset_univ P.toFinset)
    (f := fun v => seen K v * seen P v * price K P) (by
      intro v _ hv
      simp at hv
      simp [seen,hv])
  apply he.symm.trans
  refine sum_congr rfl fun v hv => ?_
  have ht := Set.mem_toFinset.mp hv
  simp [seen,ht]

variable [Fintype E] [DecidableEq V] (G : Bonds E V) (J : E → ℝ)

def pairAt (a b : V) (h k : V → ℝ) (L T : Set V) (v : V) : ℝ :=
  integral (armLaw G J h a ∅) fun K => seen K v *
    integral (armLaw G J k b (K ∩ L)) fun Q => seen Q v * price (K ∩ T) Q

def sideAt (a b : V) (h k : V → ℝ) (P : Set V) (v : V) : ℝ :=
  integral (armLaw G J h a ∅) fun K =>
    seen K v * (amount G J k b K * price K P)

theorem between_eq_sum (a b : V) (h k : V → ℝ) (L T : Set V) :
    between G J a b h k L T = ∑ v ∈ T.toFinset, pairAt G J a b h k L T v := by
  unfold pairAt integral between
  rw [sum_comm]
  refine sum_congr rfl fun K _ => ?_
  rw [← mul_sum]
  apply congrArg
  simp only [mul_sum]
  rw [sum_comm (s := T.toFinset)]
  refine sum_congr rfl fun Q _ => ?_
  rw [← mark_between K Q T,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sideLoss_eq_sum (a b : V) (h k : V → ℝ) (P : Set V) :
    sideLoss G J a b h k P = ∑ v ∈ P.toFinset, sideAt G J a b h k P v := by
  unfold sideAt integral sideLoss
  rw [sum_comm]
  refine sum_congr rfl fun K _ => ?_
  rw [← mark_side K P,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sideLoss_mono (a b : V) (h k : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    Monotone (sideLoss G J a b h k) := by
  intro P Q hPQ
  refine sum_le_sum fun K _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (arm_positive _ _ _ _ hJ hh _ _) (amount_nonneg _ _ _ _ _ hJ hk))
  by_cases hd : Disjoint K Q
  · simp [flag,hd,hd.mono_right hPQ]
  · rw [flag,flag,if_neg hd]
    split <;> simp

theorem law_marked_whole (a v : V) (h : V → ℝ) (I O : E → Prop) (S : Set V)
    (f : Set V → ℝ) :
    integral (atMark (law G J a v h I O S) v) (fun t => f t.1) =
      integral (armLaw G J h a S) (fun K => seen K v * f K) := by
  rw [atMark_integral,← law_whole G J a v h I O S]
  refine sum_congr rfl fun t _ => ?_
  by_cases hv : v ∈ t.1 <;> simp [seen,hv]

theorem pairAt_lift (a b : V) (h k : V → ℝ) (I O : E → Prop) (L T : Set V) (v : V) :
    pairAt G J a b h k L T v =
      integral (atMark (law G J a v h I O ∅) v) fun t =>
        integral (atMark (law G J b v k I O (t.1 ∩ L)) v) fun u => price (t.1 ∩ T) u.1 := by
  unfold pairAt
  rw [← law_marked_whole G J a v h I O ∅]
  exact sum_congr rfl fun t _ => congrArg _ (law_marked_whole G J b v k I O (t.1 ∩ L)
    (fun Q => price (t.1 ∩ T) Q)).symm

theorem sideAt_lift (a b : V) (h k : V → ℝ) (I O : E → Prop) (P : Set V) (v : V) :
    sideAt G J a b h k P v =
      integral (atMark (law G J a v h I O ∅) v) fun t =>
        amount G J k b t.1 * price t.1 P :=
  (law_marked_whole G J a v h I O ∅ (fun K => amount G J k b K * price K P)).symm

theorem marked_support (a v : V) (h : V → ℝ) (I O : E → Prop) (S : Set V)
    (t : View V) (ht : atMark (law G J a v h I O S) v t ≠ 0) :
    t.2.1 ⊆ t.1 ∧ v ∈ t.2.2 ∧ t.2.2 ⊆ t.1 := by
  have hv := atMark_mem ht
  rw [atMark,if_pos hv] at ht
  obtain ⟨N,rfl⟩ := law_support G J a v h I O S t ht
  have hv' : Joined G N a v := hv
  exact ⟨fun _ p => p.relax fun _ he => he.elim,Joins.refl _ _ _ _,
    fun _ p => hv'.trans (p.relax fun _ he => he.elim)⟩

theorem marked_inside (a v : V) (h : V → ℝ) (I O : E → Prop) (S : Set V)
    (t : View V) (ht : atMark (law G J a v h I O S) v t ≠ 0)
    (T : Set V) (hv : v ∈ T) (ho : ∀ e, incident G Tᶜ e → O e) :
    t.2.2 ⊆ T := by
  rw [atMark,if_pos (atMark_mem ht)] at ht
  obtain ⟨N,rfl⟩ := law_support G J a v h I O S t ht
  have hc : ClosedFor G N O (· ∈ T) := by
    intro e _ he
    exact ⟨fun _ => by_contra fun hp => he (ho e (Or.inr hp)),
      fun _ => by_contra fun hp => he (ho e (Or.inl hp))⟩
  exact fun _ p => (p _ hc).mp hv

end
end IsingCurrent.Price
