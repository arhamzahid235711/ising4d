import Ising4D.formal.Simultaneous

/-!
# Prices of enlarging a depletion set

In an exposed component K, the remaining row still depends on K.
For an enlargement by V only atoms avoiding V are compared. There is
no pointwise monotonicity assertion for the total disconnection.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset ConnectedHit Simultaneous Triple Ordered
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ)

/-- Weighted mass with both source pairs present and disconnected,
after deleting S. Both pairs are tested for missing labels. -/
def apart (a b : V) (h k : V → ℝ) (S : Set V) : ℝ :=
  pairSum (afterDeletion G J disconnection S) h k a b

/-- Disconnection after retaining only the part of the first
supplemented component lying in L as a deletion set. -/
def cutRow (a b : V) (h k : V → ℝ) (L : Set V) : ℝ :=
  ∑ K, armLaw G J h a ∅ K * amount G J k b (K ∩ L)

/-- An added hole meeting the first component. -/
def sideLoss (a b : V) (h k : V → ℝ) (T : Set V) : ℝ :=
  ∑ K, armLaw G J h a ∅ K * amount G J k b K * flag T K

/-- A newly detected intersection. The second arm is on the graph
obtained by deleting K ∩ L. -/
def between (a b : V) (h k : V → ℝ) (L T : Set V) : ℝ :=
  ∑ K, armLaw G J h a ∅ K * ∑ Q, armLaw G J k b (K ∩ L) Q * flag (K ∩ T) Q

/-- Prescribed atoms avoiding the additional holes may only increase.
The result includes a pre-existing deletion set. -/
theorem arm_avoid (h : V → ℝ) (a : V) (S T K : Set V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hd : Disjoint K T) :
    armLaw G J h a S K ≤ armLaw G J h a (S ∪ T) K := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hh x)
  by_cases ha : a ∈ S ∨ x ∈ S
  · rw [depletedMass, if_pos ha]
    exact depleted_nonneg G J _ _ _ _ hJ
  have ht := point_avoiding G (eraseSites G S J) a x (eraseSites_nonneg G S J hJ) T K hd
  unfold point at ht
  rw [depleted_empty] at ht
  rw [← depleted_union G J S T K a x ha, depletedMass, if_neg ha]
  exact ht

theorem amount_loss (h : V → ℝ) (a : V) (S T : Set V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    amount G J h a S - amount G J h a (S ∪ T) ≤
      ∑ K, armLaw G J h a S K * flag T K := by
  rw [← arm_total _ _ _ _ hJ,← arm_total _ _ _ _ hJ,← sum_sub_distrib]
  apply sum_le_sum
  intro K _
  by_cases hd : Disjoint K T
  · simp only [flag,if_pos hd,mul_zero,sub_nonpos]
    exact arm_avoid G J h a S T K hJ hh hd
  · simp only [flag,if_neg hd,mul_one]
    exact sub_le_self _ (arm_positive _ _ _ _ hJ hh _ _)

theorem apart_atoms (a b : V) (h k : V → ℝ) (S : Set V) (hJ : ∀ e, 0 ≤ J e) :
    apart G J a b h k S =
      ∑ K, ∑ Q, armLaw G J h a S K * armLaw G J k b (S ∪ K) Q := by
  have ht := congrFun (two_sources (depletedMass G J) (remaining G J) (depleted_sum G J hJ)
    (afterDeletion G J disconnection) (depleted_disconnection G J hJ) h k a b) S
  simpa only [apart,expose,mul_one,mul_sum,armLaw] using ht

theorem apart_empty (a b : V) (h k : V → ℝ) (hJ : ∀ e, 0 ≤ J e) :
    apart G J a b h k ∅ = cutRow G J a b h k Set.univ := by
  rw [apart_atoms G J a b h k ∅ hJ]
  simp only [Set.empty_union,← mul_sum,arm_total _ _ _ _ hJ,cutRow,Set.inter_univ]

/-- Equation (addcost). This uses both ordered contributions even when
the two rows differ. The price need not be attained. -/
theorem addcost (a b : V) (h k : V → ℝ) (T : Set V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    apart G J a b h k ∅ - apart G J a b h k T ≤
      sideLoss G J a b h k T + sideLoss G J b a k h T := by
  let A := armLaw G J h a
  let B := armLaw G J k b
  have hx : Exchange A B := exchange_source (depletedMass G J)
    (depleted_exchange G J hJ) h k a b
  have hs (K Q) : A ∅ K * B K Q = B ∅ Q * A Q K := by
    simpa only [Set.empty_union] using hx ∅ K Q
  have hA := arm_positive G J h a hJ hh
  have hB := arm_positive G J k b hJ hk
  have hp (K Q) :
      A ∅ K * B K Q - A T K * B (T ∪ K) Q ≤
        A ∅ K * B K Q * flag T K + B ∅ Q * A Q K * flag T Q := by
    rw [← hs K Q]
    have h₁ : 0 ≤ A ∅ K * B K Q := mul_nonneg (hA _ _) (hB _ _)
    have h₂ : 0 ≤ A T K * B (T ∪ K) Q := mul_nonneg (hA _ _) (hB _ _)
    by_cases hd : Disjoint K T
    · simp only [flag,if_pos hd,mul_zero,zero_add]
      by_cases he : Disjoint Q T
      · rw [if_pos he,mul_zero,sub_nonpos]
        rw [Set.union_comm T K]
        exact mul_le_mul (arm_avoiding G J h a hJ hh T K hd)
          (arm_avoid G J k b K T Q hJ hk he) (hB _ _) (hA _ _)
      · rw [if_neg he,mul_one]
        exact sub_le_self _ h₂
    · rw [flag,if_neg hd,mul_one]
      exact (sub_le_self _ h₂).trans (le_add_of_nonneg_right
        (mul_nonneg h₁ (flag_nonneg _ _)))
  rw [apart_atoms G J _ _ _ _ _ hJ,apart_atoms G J _ _ _ _ _ hJ,← sum_sub_distrib]
  simp only [Set.empty_union,← sum_sub_distrib]
  apply le_trans (sum_le_sum fun K _ => sum_le_sum fun Q _ => hp K Q)
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun K Q => B ∅ Q * A Q K * flag T Q)]
  simp only [A,B,← sum_mul,← mul_sum,arm_total _ _ _ _ hJ,sideLoss,le_refl]

/-- The exact comparison remaining after applying both local
sandwiches. L need not be radial. -/
theorem extendcost (a b : V) (h k : V → ℝ) (L D : Set V) (hd : L ⊆ D)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    cutRow G J a b h k L - cutRow G J a b h k D ≤
      between G J a b h k L (D \ L) := by
  rw [cutRow, cutRow,← sum_sub_distrib]
  refine sum_le_sum fun K _ => ?_
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (arm_positive _ _ _ _ hJ hh ∅ K)
  have he : K ∩ L ∪ (K ∩ (D \ L)) = K ∩ D := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_diff]
    by_cases hz : z ∈ L
    · simp [hz,hd hz]
    · simp [hz]
  exact he ▸ amount_loss G J k b (K ∩ L) (K ∩ (D \ L)) hJ hk

end
end IsingCurrent.Price
