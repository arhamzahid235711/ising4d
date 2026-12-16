import Ising4D.formal.PriceInverse

/-!
# Inverse multiplicity at a visited remote site

The earlier holes come from a single marked Palm component.  The law
of its part in a distant box is tested before any division by the visit
probability.  Peeling two equal-root currents costs a product of two
single hit masses.  Switching the two remaining terms and reversing the
pin leaves two ordinary terminal rules at the remote root.
-/

namespace IsingCurrent.Price

noncomputable section

open CurrentSwitch Finset Ordered HitSquare Detector ConnectedHit Simultaneous
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable {G : Bonds E V} {J : E → ℝ} {a v : V} {h : V → ℝ}
    {O : E → Prop} {p ε : ℝ}

/-- One reversed visit.  The price of the pin comparison is charged
in the original units p. -/
theorem Reversed.visit (z : Reversed G J a v h O p ε)
    (F : Set V → ℝ) (hf : ∀ H, 0 ≤ F H ∧ F H ≤ 1) :
    (∑ x, h x * pairW G J J (pair a v) (pair v x)
      (fun n m => F (localCluster G (n+m) O v))) ≤
      p * (integral (remote G J v h h O) F + ε) := by
  have hb (H) := (abs_of_nonneg (hf H).1).trans_le (hf H).2
  rw [← test_order G J v h J (pair a v) (fun n m => F (localCluster G (n+m) O v))
    z.nonneg (fun _ _ => hb _), remote_test G J v h h O F z.nonneg hb]
  obtain ⟨Y,hY⟩ := z.compare
  let f := fun n => test G J v h (fun m => F (localCluster G (n+m) O v))
  have ho : Observes (fun e => ¬ O e) f := by
    intro n n' he
    unfold f
    refine congrArg (test G J v h) (funext fun m => congrArg F ?_)
    exact component_agree G v O _ _ (by
      intro e h'
      simp [he e h'])
  have h' := hY.inner z.nonneg z.weight z.pin_mass zero_le_one f ho
    (fun _ => test_unit G J v h z.nonneg z.weight z.mass (fun _ => hf _))
  rw [test_pin, pair_comm v a, one_mul, inv_mul_le_iff₀ z.positive] at h'
  exact h'

private theorem peeled_visit (x y : V) (U : Set V) (F : Set V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hf : ∀ H, 0 ≤ F H ∧ F H ≤ 1) :
    let f := fun n m => F (localCluster G (n+m) (incident G Uᶜ) v)
    pairW G J J (pair a x) (pair a y) (onTotal (fun N => Joined G N v a) f) ≤
      pairW G J J (pair a v) (pair v x) f * correlation G J (pair a y) +
      correlation G J (pair a x) * pairW G J J (pair a v) (pair v y) f +
      (2 * singleHit G J U a x) * singleHit G J U a y := by
  have hb (H) := (abs_of_nonneg (hf H).1).trans_le (hf H).2
  let f := fun n m => F (localCluster G (n+m) (incident G Uᶜ) v)
  have h' := test_remote_local G J a x a y v U F hJ hb (fun H => (hf H).1)
  have he : (fun N => Joined G N v a) = (fun N => Joined G N a v) :=
    funext fun _ => propext ⟨Joins.symm,Joins.symm⟩
  have hswap : pairW G J J 0 (pair a y) (onTotal (fun N => Joined G N v a) f) =
      pairW G J J (pair a y) 0 (onTotal (fun N => Joined G N v a) f) := by
    rw [pairW_comm]
    refine congrArg (pairW G J J (pair a y) 0) (funext fun n => funext fun m => ?_)
    simp only [onTotal,f,add_comm m n]
  have hs (w : V) : pairW G J J (pair a w) 0 (onTotal (fun N => Joined G N v a) f) =
      pairW G J J (pair a v) (pair v w) f := by
    rw [he]
    exact weighted_visit G J a w v
      (fun N => F (localCluster G N (incident G Uᶜ) v)) (fun _ => hb _)
  simp only [or_self, mul_one] at h'
  rw [hswap,hs,hs] at h'
  change pairW G J J _ _ _ ≤ _ + _ + _
  dsimp only [f] at *
  linarith only [h']

theorem Reversed.peel (z : Reversed G J a v h (incident G Uᶜ) p ε)
    (ha : amount G J h a ∅ ≤ 1)
    (F : Set V → ℝ) (hf : ∀ H, 0 ≤ F H ∧ F H ≤ 1) :
    average h h (fun x y => pairW G J J (pair a x) (pair a y)
      (onTotal (fun N => Joined G N v a)
        (fun n m => F (localCluster G (n+m) (incident G Uᶜ) v)))) ≤
      2*p*(integral (remote G J v h h (incident G Uᶜ)) F + ε) +
        2*(∑ x, h x * singleHit G J U a x)^2 := by
  let f := fun n m => F (localCluster G (n+m) (incident G Uᶜ) v)
  let q := fun x => pairW G J J (pair a v) (pair v x) f
  let c := fun x => correlation G J (pair a x)
  let u := fun x => singleHit G J U a x
  apply (average_le h h z.weight z.weight (fun x y =>
    peeled_visit (v:=v) (a:=a) x y U F z.nonneg hf)).trans
  rw [average_add,average_add,average_mul,average_mul,average_mul]
  have hm : (∑ x, h x * c x) ≤ 1 := by simpa only [amount,Ordered.row,remaining_empty] using ha
  have hq : 0 ≤ ∑ x, h x * q x := by
    refine sum_nonneg fun x _ => mul_nonneg (z.weight x) ?_
    rw [show q x = pairW G J J (pair a v) (pair v x) f by rfl,pairW_eq_tsum]
    exact tsum_nonneg fun t => mul_nonneg (mul_nonneg
      (W_nonneg _ _ _ z.nonneg _) (W_nonneg _ _ _ z.nonneg _)) (hf _).1
  have ht := mul_le_of_le_one_right hq hm
  have he : (∑ x, h x * (2 * u x)) = 2 * ∑ x, h x * u x := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  have hz := z.visit F hf
  dsimp only [q,c,f,u] at *
  linarith only [ht,hz]


/-- Average over the original equal-root Palm law.  The argument of
the inverse is the whole sampled component intersected with the window.
It contains the smaller observed component whenever the mark is present. -/
theorem Reversed.inverse_visit {r : V → ℕ} {m : ℕ}
    (z : Reversed G J a v h (above G r m) p ε)
    (ha : amount G J h a ∅ ≤ 1) (hv : r v ≤ m) :
    let U := {x | r x ≤ m}
    let ν := remote G J v h h (above G r m)
    integral (marked (clusterMass G J) h a)
      (fun P => if v ∈ P then singleInverse ν (P ∩ U) else 0) ≤
      2*p*(pairInverse ν + ε) + 2*(∑ x, h x * singleHit G J U a x)^2 := by
  let U := {x | r x ≤ m}
  let ν := remote G J v h h (above G r m)
  let F := singleInverse ν
  have hν : ∀ H, 0 ≤ ν H := remote_nonneg G J v h h (above G r m)
    z.nonneg z.weight z.weight
  have hνm : (∑ H, ν H) ≤ 1 := remote_unit _ _ _ _ _ z.nonneg z.weight z.mass
  have hf (H) : 0 ≤ F H ∧ F H ≤ 1 :=
    integral_unit hν hνm (fun L => price_bounds L H)
  have hmean : integral ν F = pairInverse ν := by
    refine congrArg (integral ν) (funext fun H => congrArg (integral ν) ?_)
    exact funext fun L => price_comm L H
  have he : above G r m = incident G Uᶜ := by
    funext e
    simp [above,incident,U]
  have zz := z
  rw [he] at zz
  have h' := zz.peel ha F hf
  rw [← he] at h'
  change _ ≤ 2*p*(integral ν F + ε) + _ at h'
  rw [hmean] at h'
  apply le_trans _ h'
  rw [← remote_whole,remote_integral]
  refine average_le h h z.weight z.weight fun x y => ?_
  let A := fun N => localCluster G N (fun _ => False) a
  let B := fun N => localCluster G N (above G r m) v
  have hb (H) := (abs_of_nonneg (hf H).1).trans_le (hf H).2
  refine pairW_mono _ _ _ _ _ z.nonneg z.nonneg (L:=1) (R:=1) ?_ ?_ ?_
  · intro n k
    split
    · exact hb _
    · simp
  · intro n k
    unfold onTotal
    split
    · exact hb _
    · simp
  intro n k _ _
  let N := n+k
  change (if v ∈ A N then F (A N ∩ U) else 0) ≤
    (if Joined G N v a then F (B N) else 0)
  have hj : Joined G N v a ↔ v ∈ A N := ⟨Joins.symm,Joins.symm⟩
  rw [hj]
  split
  · rename_i hav
    have hs : B N ⊆ A N ∩ U := fun w hw =>
      ⟨Joins.trans hav (localCluster_inside G N _ v hw), local_height G r v m hv N w hw⟩
    refine sum_le_sum fun H _ => ?_
    by_cases hn : ν H = 0
    · rw [hn,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (price_local Set.Subset.rfl hs
      (Set.not_disjoint_iff.mpr ⟨v,Joins.refl _ _ _ _,remote_root _ _ _ _ _ _ _ hn⟩)) (hν H)
  · exact le_rfl

end
end IsingCurrent.Price
