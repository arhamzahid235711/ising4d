import Ising4D.formal.PriceCut
import Ising4D.formal.PriceGap

/-!
# Restoring a middle deletion for joint events

The pair comparison is applied with fixed endpoint labels, then summed.
The partition error is charged to the mass in the old graph. There is
no division by that mass or by the tested disconnection.
-/

namespace IsingCurrent.Price
noncomputable section
open Detector Finset ConnectedHit Simultaneous Triple Ordered
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ) (a b : V) (h k : V → ℝ)

theorem apart_erase (U : Set V) :
    apart G J a b h k U = apart G (eraseSites G U J) a b
      (terminalWeight h U a) (terminalWeight k U b) ∅ := by
  rw [apart,apart,after_empty,pairSum,pairSum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases ha : a ∈ U ∨ x ∈ U <;> by_cases hb : b ∈ U ∨ y ∈ U <;>
    simp [afterDeletion,terminalWeight,ha,hb]

theorem tested_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    (P : Event E) : 0 ≤ tested G J a b h k P :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hh x) (hk y)) (pairEvent_nonneg G J a x b y hJ P)

theorem tested_bound (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    (P : Event E) : tested G J a b h k P ≤ amount G J h a ∅ * amount G J k b ∅ := by
  rw [← mul_one (amount G J h a ∅ * _),← average_amount]
  refine average_le h k hh hk fun x y => ?_
  rw [mul_one,← pairEvent_compl G J a x b y P]
  exact le_add_of_nonneg_right (pairEvent_nonneg _ _ _ _ _ _ hJ _)

variable {G J} {K : E → ℝ} {I : E → Prop} {κ : ℝ}

theorem Restore.tested_ratio (q : Restore G J K I κ)
    {h' k' : V → ℝ} (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    (hh' : h ≤ h') (hk' : k ≤ k') (P : Event E) (hp : Uses I P) :
    partition_ratio G J K I * partition_ratio G J K I * tested G K a b h k P ≤
      tested G J a b h' k' P := by
  simp only [tested,average,mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hu := pair_sgdom G J J K K I I (pair a x) (pair b y) (eventTest P)
    q.nonneg q.nonneg q.le q.le q.agree q.agree hp.eventTest
    (fun n m => by unfold eventTest; split <;> simp) (eventTest_bound P)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (hh x) (hk y))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (hh' x) (hk' y) (hk y) ((hh x).trans (hh' x)))
      (pairEvent_nonneg _ _ _ _ _ _ q.full _))

theorem Restore.tested_cost (q : Restore G J K I κ)
    {h' k' : V → ℝ} (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    (hh' : h ≤ h') (hk' : k ≤ k') (P : Event E) (hp : Uses I P) :
    tested G K a b h k P ≤ tested G J a b h' k' P +
      amount G K h a ∅ * amount G K k b ∅ * (2*κ) := by
  have h₁ := q.tested_ratio a b h k hh hk hh' hk' P hp
  have h₂ : 1 - partition_ratio G J K I * partition_ratio G J K I ≤ 2*κ := by
    linarith only [sq_nonneg (partition_ratio G J K I - 1),q.defect]
  have h₃ := mul_le_mul h₂ (tested_bound G K a b h k q.nonneg hh hk P)
    (tested_nonneg G K a b h k q.nonneg hh hk P)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) q.price_nonneg)
  linarith only [h₁,h₃]

theorem Restore.restricted_cost {r : V → ℕ} {C : Cut} {d N : ℕ}
    (q : Restore G J K (fun e => inside G r d e ∨ outside G r N e) κ)
    (hN : N < C.m) (U : Set V) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    restricted G K a b (terminalWeight h U a) (terminalWeight k U b) r d C ≤
      restricted G J a b h k r d C +
      amount G K (terminalWeight h U a) a ∅ * amount G K (terminalWeight k U b) b ∅ * (2*κ) := by
  refine q.tested_cost a b _ _ (terminalWeight_nonneg hh _ _) (terminalWeight_nonneg hk _ _)
    (fun x => ?_) (fun y => ?_) _ ?_
  · unfold terminalWeight
    split
    · exact hh _
    · exact le_rfl
  · unfold terminalWeight
    split
    · exact hk _
    · exact le_rfl
  · exact ((uses_local G r d d a b le_rfl).enlarge (fun _ h => Or.inl h)).avoid
      ((uses_exterior G r C N hN).enlarge (fun _ h => Or.inr h))

end
end IsingCurrent.Price
