import Ising4D.formal.CJNLinks

/-!
# The factorial cost of splitting connected coefficients

Allow all allocations in the cost sum, including those with an odd
child. For a block of n + 2 labels, the resulting sum is (n + 1)!.
This slightly larger elementary budget avoids tangent series and
can be paid before identifying a terminal chain.
-/

namespace IsingCurrent.CJN.Links

open Finset
open scoped Classical
noncomputable section

variable {L : Type*} [DecidableEq L]

/-- One label is selected as the distinguished starting point. -/
def cost (A : Finset L) : ℝ := (A.card - 1).factorial

def budget (F : Family L) : ℝ := ∏ A ∈ F, cost A

omit [DecidableEq L] in
theorem budget_nonneg (F : Family L) : 0 ≤ budget F :=
  prod_nonneg fun _ _ => Nat.cast_nonneg _

omit [DecidableEq L] in
theorem budget_pairs {F : Family L} (h : ∀ A ∈ F, A.card = 2) :
    budget F = 1 := by
  exact prod_eq_one fun A ha => by norm_num [cost,h A ha]

theorem factorial_sum (C : Finset L) :
    (∑ S ∈ C.powerset, (S.card.factorial : ℝ) * (C \ S).card.factorial) =
      ((C.card+1).factorial : ℝ) := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert i C hi ih =>
    rw [Jet.subset_insert hi,← sum_add_distrib,card_insert_of_not_mem hi,
      Nat.factorial_succ (C.card+1),Nat.cast_mul,← ih,mul_sum]
    refine sum_congr rfl fun S hs => ?_
    have hsc := mem_powerset.mp hs
    have his : i ∉ S := fun h => hi (hsc h)
    have hc : i ∉ C \ S := fun h => hi (mem_sdiff.mp h).1
    have he : insert i C \ S = insert i (C \ S) := by
      ext x
      by_cases hx : x = i
      · subst x; simp [his]
      · simp [hx]
    have he' : insert i C \ insert i S = C \ S := by
      ext x
      by_cases hx : x = i
      · subst x; simp [hi]
      · simp [hx]
    have hh : (C.card:ℝ) = (S.card:ℝ) + ((C \ S).card:ℝ) := by
      rw [← Nat.cast_add,Nat.cast_inj,add_comm,card_sdiff_add_card_eq_card hsc]
    rw [he,he',card_insert_of_not_mem hc,card_insert_of_not_mem his,
      Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    rw [hh]
    ring

variable {F : Family L} {A C S : Finset L} {i j : L}

def child (F : Family L) (A : Finset L) (i j : L) (C S : Finset L) : Family L :=
  insert (insert i S) (insert (insert j (C \ S)) (F.erase A))

theorem allocation_union (hs : S ⊆ C) :
    insert i S ∪ insert j (C \ S) = insert i (insert j C) := by
  ext x
  simp only [mem_union,mem_insert,mem_sdiff]
  by_cases hx : x ∈ S
  · simp [hx,hs hx]
  · simp [hx]

theorem allocation_disjoint (hi : i ∉ C) (hj : j ∉ C) (hne : i ≠ j) (hs : S ⊆ C) :
    Disjoint (insert i S) (insert j (C \ S)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  rcases mem_insert.mp hx with rfl|hx
  · exact (mem_insert.mp hy).elim hne fun h => hi (mem_sdiff.mp h).1
  · exact (mem_insert.mp hy).elim (fun h => hj (h ▸ hs hx)) fun h => (mem_sdiff.mp h).2 hx

theorem allocation_product (hf : EvenFamily F) (ha : A ∈ F)
    (he : insert i (insert j C) = A) (hi : i ∉ C) (hj : j ∉ C) (hne : i ≠ j)
    (hs : S ⊆ C) (f : Finset L → ℝ) :
    (∏ B ∈ child F A i j C S, f B) =
      f (insert i S) * f (insert j (C \ S)) * ∏ B ∈ F.erase A, f B := by
  have hu := (allocation_union (i := i) (j := j) hs).trans he
  have hd := allocation_disjoint hi hj hne hs
  obtain ⟨h₁,h₂⟩ := split_away hf ha hu hd
  rw [child,prod_insert (not_mem_of_disjoint (insert_nonempty _ _) h₁),
    prod_insert (not_mem_of_disjoint (insert_nonempty _ _) h₂),mul_assoc]

theorem budget_sum (hf : EvenFamily F) (ha : A ∈ F)
    (he : insert i (insert j C) = A) (hi : i ∉ C) (hj : j ∉ C) (hne : i ≠ j) :
    ∑ S ∈ C.powerset, budget (child F A i j C S) = budget F := by
  have hb : budget F = cost A * budget (F.erase A) :=
    (mul_prod_erase F cost ha).symm
  have hi' : i ∉ insert j C := by simp [hne,hi]
  have hA : cost A = ((C.card+1).factorial : ℝ) := by
    rw [cost,← he,card_insert_of_not_mem hi',card_insert_of_not_mem hj,Nat.add_sub_cancel]
  rw [hb,hA,← factorial_sum, Finset.sum_mul]
  refine sum_congr rfl fun S hs => ?_
  have hsc := mem_powerset.mp hs
  have his : i ∉ S := fun h => hi (hsc h)
  have hjc : j ∉ C \ S := fun h => hj (mem_sdiff.mp h).1
  rw [budget,allocation_product hf ha he hi hj hne hsc]
  simp only [cost,card_insert_of_not_mem his,card_insert_of_not_mem hjc,Nat.add_sub_cancel,budget]

end
end IsingCurrent.CJN.Links
