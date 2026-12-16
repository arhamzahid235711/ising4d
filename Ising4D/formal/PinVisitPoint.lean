import Ising4D.formal.PinIdentity
import Ising4D.formal.RemoteVisit
import Ising4D.formal.HitProduct

/-!
# A pinned equal-root visit in the original lattice units

The first leg is normalised by the infinite-volume two-point function.
The second is weighted by the full susceptibility. The finite rows have
mass at most one, and the upper bound permits every coincidence of labels.
-/

namespace IsingCurrent.Price

noncomputable section
open CurrentSwitch Finset Ordered HitSquare Detector ConnectedHit Simultaneous HitProduct
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable {G : Bonds E V} {J : E → ℝ} {a v x : V} {h k : V → ℝ}
    {O Y : E → Prop} {p q r ε : ℝ}

theorem remote_point_two (G : Bonds E V) (J : E → ℝ) (a v x y : V) (hJ : ∀ e, 0 ≤ J e) :
    pairW G J J (pair a x) (pair a y)
      (fun n m => if v ∈ localCluster G (n+m) (fun _ => False) a then 1 else 0) ≤
    (correlation G J (pair a v) * correlation G J (pair v x)) * correlation G J (pair a y) +
    correlation G J (pair a x) * (correlation G J (pair a v) * correlation G J (pair v y)) := by
  have h := set_union_hit G J a x a y {v} hJ
  have he (N : Counts E) : Touch G N (· ∈ ({v} : Set V)) a ↔ Joined G N a v := by
    simp [Touch]
  simp only [he,or_self] at h
  have sw := eventMass_swap G J 0 (pair a y) (fun N => Joined G N a v)
  unfold eventMass at sw
  rw [sw,one_visit,one_visit,mul_comm _ (correlation G J (pair a x))] at h
  exact h

theorem remote_point (G : Bonds E V) (J : E → ℝ) (a v : V) (h k : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) :
    integral (remote G J a h k (fun _ => False)) (fun P => if v ∈ P then 1 else 0) ≤
    correlation G J (pair a v) *
      (amount G J h v ∅ * amount G J k a ∅ + amount G J h a ∅ * amount G J k v ∅) := by
  rw [remote_integral]
  refine (average_le h k hh hk (remote_point_two G J a v · · hJ)).trans_eq ?_
  rw [average_add,average_mul,average_mul]
  have hs (u : V → ℝ) :
      (∑ x, u x * (correlation G J (pair a v) * correlation G J (pair v x))) =
        correlation G J (pair a v) * amount G J u v ∅ := by
    simp only [amount,Ordered.row,remaining_empty,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hs h,hs k]
  simp only [amount,Ordered.row,remaining_empty]
  ring

end
end IsingCurrent.Price

namespace IsingLattice.Charges

noncomputable section
open IsingCurrent CurrentSwitch Finset Filter Ordered Price Detector ConnectedHit HitProduct
open scoped Classical Topology

variable {S : Finset Site} {β C ξ η ε : ℝ} {z a v : S} {m r M N : ℕ}

theorem pinVisit_point (hβ : 0 ≤ β) (hs : Summable (G β)) (z a v : S) (hz : z.val = 0) :
    integral (pinVisit β z a) (fun P => if v ∈ P then 1 else 0) ≤
      G β v.val * (1 + G β (v.val-a.val) / G β a.val) := by
  let j : bonds S → ℝ := fun _ => β
  have hj : ∀ e, 0 ≤ j e := fun _ => hβ
  have h₁ := pin_amount_le hβ hj (fun _ => le_rfl) z a v _ le_rfl
  have h₂ := pin_amount_one hβ hj (fun _ => le_rfl) z a _ le_rfl
  have h₃ := spin_corr_le S j β hj hβ (fun _ => le_rfl) z v
  rw [hz,sub_zero,← neg_sub,G_neg hβ] at h₁
  rw [hz,sub_zero] at h₃
  have nh := atPin_nonneg hβ z a
  have nk := weight_nonneg_palm (S:=S) hβ hs
  have nz (x : S) := Simultaneous.amount_nonneg (spinGraph S) j (atPin β z a) x ∅ hj nh
  have nu (x : S) := Simultaneous.amount_nonneg (spinGraph S) j (palmWeight S β) x ∅ hj nk
  refine (Price.remote_point (spinGraph S) j z v _ _ hj nh nk).trans ?_
  rw [add_comm (1:ℝ)]
  exact mul_le_mul h₃ (add_le_add
    ((mul_le_of_le_one_right (nz v) (palm_row_le S hβ hs z)).trans h₁)
    ((mul_le_of_le_one_right (nz z) (palm_row_le S hβ hs v)).trans h₂))
    (add_nonneg (mul_nonneg (nz v) (nu z)) (mul_nonneg (nz z) (nu v))) (G_nonneg hβ _)

theorem pinVisit_point_mul (hβ : 0 ≤ β) (hs : Summable (G β)) (z a v : S) (hz : z.val = 0) :
    G β a.val * integral (pinVisit β z a) (fun P => if v ∈ P then 1 else 0) ≤
      G β v.val * (G β a.val + G β (v.val-a.val)) := by
  by_cases h : G β a.val = 0
  · rw [h,zero_mul,zero_add]
    exact mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _)
  refine (mul_le_mul_of_nonneg_left (pinVisit_point hβ hs z a v hz) (G_nonneg hβ _)).trans_eq ?_
  field_simp

end
end IsingLattice.Charges
