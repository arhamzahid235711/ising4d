import Ising4D.formal.CJNRules

/-!
# Independent finite assignments of mark locations

Use one finite product space throughout the recursion. Each active
coordinate has weight w on P. Inactive coordinates are pinned to a
dummy site b and contribute one. Swapping one coordinate with an
extra site proves the exact elimination rule, even if P is empty.
-/

namespace IsingCurrent.CJN.Links

open Finset
open scoped Classical
noncomputable section

variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V]

def slot (P : Finset V) (w : V → ℝ) (z : V) : ℝ :=
  if z ∈ P then w z else 0

def pin (b z : V) : ℝ := if z = b then 1 else 0

def weight (b : V) (P : Finset V) (w : V → ℝ) (M : Finset I) (ω : I → V) : ℝ :=
  ∏ i, if i ∈ M then slot P w (ω i) else pin b (ω i)

theorem weight_nonneg (b : V) (P : Finset V) (w : V → ℝ) (M : Finset I)
    (hw : ∀ z ∈ P, 0 ≤ w z) (ω : I → V) : 0 ≤ weight b P w M ω := by
  refine prod_nonneg fun i _ => ?_
  by_cases hi : i ∈ M
  · rw [if_pos hi,slot]
    split
    · exact hw _ ‹_›
    · exact le_rfl
  · rw [if_neg hi,pin]
    split <;> simp

theorem weight_empty (b : V) (P : Finset V) (w : V → ℝ) (ω : I → V) :
    weight b P w ∅ ω = if ω = (fun _ => b) then 1 else 0 := by
  by_cases he : ω = (fun _ => b)
  · subst ω; simp [weight,pin]
  · have hn : ∃ i, ω i ≠ b := by
      by_contra! h
      exact he (funext h)
    obtain ⟨i,hi⟩ := hn
    rw [if_neg he,weight]
    exact prod_eq_zero (mem_univ i) (by simp [pin,hi])

omit [Fintype I] [DecidableEq V] in
def exchangeSite (i : I) : ((I → V) × V) ≃ ((I → V) × V) :=
  Function.Involutive.toPerm (fun t => (Function.update t.1 i t.2,t.1 i)) (by
    rintro ⟨ω,z⟩
    simp)

theorem weight_exchange (b : V) (P : Finset V) (w : V → ℝ) (M : Finset I) (i : I)
    (hi : i ∈ M) (ω : I → V) (z : V) :
    weight b P w M (Function.update ω i z) * pin b (ω i) =
      slot P w z * weight b P w (M.erase i) ω := by
  rw [weight,weight,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ (mem_univ i)]
  rw [if_pos hi,Function.update_self,if_neg (not_mem_erase _ _),mul_assoc,mul_comm _ (pin b _)]
  refine congrArg (slot P w z * ·) (congrArg (pin b (ω i) * ·) (prod_congr rfl fun j hj => ?_))
  have h := (mem_erase.mp hj).1
  simp [mem_erase,h,Function.update_of_ne h]

variable [Fintype V]

theorem sum_empty (b : V) (P : Finset V) (w : V → ℝ) (f : (I → V) → ℝ) :
    (∑ ω, weight b P w ∅ ω * f ω) = f (fun _ => b) := by
  simp [weight_empty]

theorem sum_site (b : V) (P : Finset V) (w : V → ℝ) (M : Finset I) (i : I)
    (hi : i ∈ M) (f : (I → V) → ℝ) :
    (∑ ω, weight b P w M ω * f ω) =
      ∑ z ∈ P, w z * ∑ ω, weight b P w (M.erase i) ω * f (Function.update ω i z) := by
  let g := fun t : (I → V) × V => weight b P w M t.1 * pin b t.2 * f t.1
  have h₁ : (∑ t, g t) = (∑ ω, weight b P w M ω * f ω) := by
    rw [Fintype.sum_prod_type]
    simp [g,pin,ite_mul,mul_ite]
  rw [← h₁,← (exchangeSite i).sum_comp g,Fintype.sum_prod_type,sum_comm]
  have h₂ (z : V) :
      (∑ ω, g (exchangeSite i (ω,z))) =
        if z ∈ P then w z * ∑ ω, weight b P w (M.erase i) ω * f (Function.update ω i z)
        else 0 := by
    change (∑ ω, weight b P w M (Function.update ω i z) * pin b (ω i) *
      f (Function.update ω i z)) = _
    simp only [weight_exchange b P w M i hi,mul_assoc,slot]
    split <;> simp [*,mul_sum]
  simp_rw [h₂]
  rw [sum_ite_mem,univ_inter]

theorem sum_marks (b : V) (P : Finset V) (w h : V → ℝ) (M : Finset I) :
    (∑ ω, weight b P w M ω * ∏ i ∈ M, h (ω i)) =
      (∑ z ∈ P, w z * h z)^M.card := by
  induction M using Finset.induction_on with
  | empty => rw [sum_empty]; simp
  | @insert i M hi ih =>
    rw [sum_site b P w (insert i M) i (mem_insert_self _ _),card_insert_of_not_mem hi,
      pow_succ',Finset.sum_mul,erase_insert hi]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_assoc,← ih]
    apply congrArg (w z * ·)
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [prod_insert hi,Function.update_self,mul_left_comm]
    have he : (∏ j ∈ M, h (Function.update ω i z j)) = ∏ j ∈ M, h (ω j) := by
      refine prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    rw [he]

end
end IsingCurrent.CJN.Links
