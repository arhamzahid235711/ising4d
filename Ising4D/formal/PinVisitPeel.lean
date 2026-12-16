import Ising4D.formal.PinVisitPoint

/-!
# Two different terminal rules at the remote visit

The component meeting v is charged before any normalization by its
visit probability. Keep the two switched terms separate. Their errors
have different endpoint weights when one leg of the current is fixed.
-/

namespace IsingCurrent.Price

noncomputable section
open CurrentSwitch Finset Ordered HitSquare Detector ConnectedHit Simultaneous HitProduct
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable {G : Bonds E V} {J : E → ℝ} {a v x : V} {h k : V → ℝ}
    {O Y : E → Prop} {p q r ε : ℝ}

/-- The tested switched mass with the common vertex v held fixed. -/
def remoteLeg (G : Bonds E V) (J : E → ℝ) (a v : V) (O : E → Prop)
    (F : Set V → ℝ) (x : V) :=
  pairW G J J (pair a v) (pair v x) (fun n m => F (localCluster G (n+m) O v))

omit [Fintype V] in
theorem remoteLeg_bounds (hJ : ∀ e, 0 ≤ J e) (a v : V) (O : E → Prop)
    {F : Set V → ℝ} (hf : ∀ H, 0 ≤ F H ∧ F H ≤ 1) (x : V) :
    0 ≤ remoteLeg G J a v O F x ∧ remoteLeg G J a v O F x ≤
      correlation G J (pair a v) * correlation G J (pair v x) := by
  constructor
  · rw [remoteLeg,pairW_eq_tsum]
    exact tsum_nonneg fun t => mul_nonneg
      (mul_nonneg (W_nonneg _ _ _ hJ _) (W_nonneg _ _ _ hJ _)) (hf _).1
  · rw [← pairW_one]
    exact pairW_mono _ _ _ _ _ hJ hJ
      (fun _ _ => (abs_of_nonneg (hf _).1).trans_le (hf _).2)
      (fun _ _ => le_of_eq abs_one) (fun _ _ _ _ => (hf _).2)

theorem remoteLeg_swap (G : Bonds E V) (J : E → ℝ) (a v : V) (O : E → Prop)
    (F : Set V → ℝ) (hf : ∀ H, 0 ≤ F H ∧ F H ≤ 1) (x : V) :
    pairW G J J 0 (pair a x) (onTotal (fun N => Joined G N v a)
      (fun n m => F (localCluster G (n+m) O v))) = remoteLeg G J a v O F x := by
  rw [pairW_comm]
  refine Eq.trans ?_ (weighted_visit G J a x v (fun N => F (localCluster G N O v))
    (fun _ => (abs_of_nonneg (hf _).1).trans_le (hf _).2))
  apply congrArg (pairW G J J (pair a x) 0)
  funext n m
  have h : Joined G (n+m) v a ↔ Joined G (n+m) a v := ⟨Joins.symm,Joins.symm⟩
  simp only [onTotal,add_comm m n,h]

theorem remoteLeg_split (G : Bonds E V) (J : E → ℝ) (a v : V) (U : Set V)
    (hJ : ∀ e, 0 ≤ J e) (F : Set V → ℝ) (hf : ∀ H, 0 ≤ F H ∧ F H ≤ 1) (x y : V) :
    pairW G J J (pair a x) (pair a y) (onTotal (fun N => Joined G N v a)
      (fun n m => F (localCluster G (n+m) (incident G Uᶜ) v))) ≤
      remoteLeg G J a v (incident G Uᶜ) F x * correlation G J (pair a y) +
      correlation G J (pair a x) * remoteLeg G J a v (incident G Uᶜ) F y +
      (2*singleHit G J U a x)*singleHit G J U a y := by
  have h := test_remote_local G J a x a y v U F hJ
    (fun H => (abs_of_nonneg (hf H).1).trans_le (hf H).2) (fun H => (hf H).1)
  simp only [or_self,mul_one] at h
  rw [remoteLeg_swap G J a v _ F hf y] at h
  have hx := weighted_visit G J a x v (fun N => F (localCluster G N (incident G Uᶜ) v))
    (fun _ => (abs_of_nonneg (hf _).1).trans_le (hf _).2)
  have he : (fun N => Joined G N a v) = (fun N => Joined G N v a) :=
    funext fun _ => propext ⟨Joins.symm,Joins.symm⟩
  rw [he] at hx
  dsimp only at hx
  rw [hx] at h
  unfold remoteLeg at *
  linarith only [h]

def hitLeg (G : Bonds E V) (J : E → ℝ) (U : Set V) (a : V) (h : V → ℝ) :=
  ∑ x, h x * singleHit G J U a x

theorem mixed_peel (G : Bonds E V) (J : E → ℝ) (a v : V) (h k : V → ℝ)
    (U : Set V) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x)
    (hh' : amount G J h a ∅ ≤ 1) (hk' : amount G J k a ∅ ≤ 1)
    (F : Set V → ℝ) (hf : ∀ H, 0 ≤ F H ∧ F H ≤ 1) :
    average h k (fun x y => pairW G J J (pair a x) (pair a y)
        (onTotal (fun N => Joined G N v a)
          (fun n m => F (localCluster G (n+m) (incident G Uᶜ) v)))) ≤
      (∑ x, h x * remoteLeg G J a v (incident G Uᶜ) F x) +
      (∑ y, k y * remoteLeg G J a v (incident G Uᶜ) F y) +
      2 * hitLeg G J U a h * hitLeg G J U a k := by
  apply (average_le h k hh hk (remoteLeg_split G J a v U hJ F hf)).trans
  rw [average_add,average_add,average_mul,average_mul,average_mul]
  have hhit : (∑ x, h x * (2*singleHit G J U a x)) = 2 * hitLeg G J U a h := by
    rw [hitLeg,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hhit]
  simp only [amount,Ordered.row,remaining_empty] at hh' hk'
  exact add_le_add (add_le_add
    (mul_le_of_le_one_right
      (sum_nonneg fun x _ => mul_nonneg (hh x) (remoteLeg_bounds hJ a v _ hf x).1) hk')
    (mul_le_of_le_one_left
      (sum_nonneg fun y _ => mul_nonneg (hk y) (remoteLeg_bounds hJ a v _ hf y).1) hh')) le_rfl

theorem mixed_inverse (G : Bonds E V) (J : E → ℝ) (a v : V) (h k : V → ℝ)
    (d : V → ℕ) (m : ℕ) (hv : d v ≤ m)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x)
    (hh' : amount G J h a ∅ ≤ 1) (hk' : amount G J k a ∅ ≤ 1)
    (hv' : amount G J k v ∅ ≤ 1) :
    let U := {x | d x ≤ m}
    let O := above G d m
    let ν := remote G J v k k O
    integral (remote G J a h k (fun _ => False))
      (fun P => if v ∈ P then singleInverse ν (P ∩ U) else 0) ≤
      (∑ x, h x * remoteLeg G J a v O (singleInverse ν) x) +
      (∑ y, k y * remoteLeg G J a v O (singleInverse ν) y) +
      2 * hitLeg G J U a h * hitLeg G J U a k := by
  let U := {x | d x ≤ m}
  let O := above G d m
  let ν := remote G J v k k O
  let F := singleInverse ν
  have hν := remote_nonneg G J v k k O hJ hk hk
  have hf (H) : 0 ≤ F H ∧ F H ≤ 1 :=
    integral_unit hν (remote_unit G J v k O hJ hk hv') (fun L => price_bounds L H)
  have hb (H) := (abs_of_nonneg (hf H).1).trans_le (hf H).2
  have he : O = incident G Uᶜ := by funext e; simp [O,above,incident,U]
  have hp := mixed_peel G J a v h k U hJ hh hk hh' hk' F hf
  rw [← he] at hp
  apply le_trans _ hp
  rw [remote_integral]
  refine average_le h k hh hk (fun x y => pairW_mono _ _ _ _ _ hJ hJ (L:=1) (R:=1) ?_ ?_ ?_)
  · intro n l
    split
    · exact hb _
    · simp
  · intro n l
    unfold onTotal
    split
    · exact hb _
    · simp
  intro n l _ _
  let N := n+l
  let A := localCluster G N (fun _ => False) a
  let B := localCluster G N O v
  change (if v ∈ A then F (A ∩ U) else 0) ≤ (if Joined G N v a then F B else 0)
  have hj : Joined G N v a ↔ v ∈ A := ⟨Joins.symm,Joins.symm⟩
  rw [hj]
  split
  · rename_i ha
    have hs : B ⊆ A ∩ U := fun w hw =>
      ⟨Joins.trans ha (localCluster_inside G N _ v hw),local_height G d v m hv N w hw⟩
    refine sum_le_sum fun H _ => ?_
    by_cases hn : ν H = 0
    · rw [hn,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (price_local Set.Subset.rfl hs
      (Set.not_disjoint_iff.mpr ⟨v,Joins.refl _ _ _ _,remote_root _ _ _ _ _ _ _ hn⟩)) (hν H)
  · exact le_rfl

end
end IsingCurrent.Price
