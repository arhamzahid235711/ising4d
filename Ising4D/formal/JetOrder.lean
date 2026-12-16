import Ising4D.formal.CJNKeep
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite-order comparison of labelled coefficients

All sign arguments are truncated at a fixed degree. A product uses
coefficients of each argument through that degree only. The reciprocal
of 1−U has nonnegative coefficients to the same order as U.
-/

namespace IsingCurrent.CJN.Jet
noncomputable section
open Finset
variable {V I : Type*} {n m : ℕ} {f g : Jet V}

def PosTo (n : ℕ) (f : Jet V) : Prop := ∀ w : List V, w.length ≤ n → 0 ≤ f w

theorem PosTo.restrict (hf : PosTo n f) (hm : m ≤ n) : PosTo m f :=
  fun w hw => hf w (hw.trans hm)

theorem PosTo.deriv (hf : PosTo (n+1) f) (x : V) : PosTo n (D x f) :=
  fun w hw => hf (x::w) (by simpa using hw)

theorem posTo_cons (h₀ : 0 ≤ f []) (h : ∀ x, PosTo n (D x f)) : PosTo (n+1) f := by
  intro w hw
  cases w with
  | nil => exact h₀
  | cons x w => exact h x w (by simpa using hw)

theorem PosTo.add (hf : PosTo n f) (hg : PosTo n g) : PosTo n (f+g) :=
  fun w hw => add_nonneg (hf w hw) (hg w hw)

theorem PosTo.scale (hf : PosTo n f) {a : ℝ} (ha : 0 ≤ a) : PosTo n (C a * f) := by
  intro w hw
  rw [C_mul]
  exact mul_nonneg ha (hf w hw)

theorem posTo_sum (s : Finset I) (F : I → Jet V) (h : ∀ i ∈ s, PosTo n (F i)) :
    PosTo n (∑ i ∈ s, F i) := by
  intro w hw
  rw [val_sum]
  exact sum_nonneg fun i hi => h i hi w hw

theorem PosTo.mul (hf : PosTo n f) (hg : PosTo n g) : PosTo n (f*g) := by
  induction n generalizing f g with
  | zero =>
    intro w hw
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    exact mul_nonneg (hf [] le_rfl) (hg [] le_rfl)
  | succ n ih =>
    refine posTo_cons (mul_nonneg (hf [] (Nat.zero_le _)) (hg [] (Nat.zero_le _))) ?_
    intro x
    rw [D_mul]
    exact (ih (hf.deriv x) (hg.restrict n.le_succ)).add
      (ih (hf.restrict n.le_succ) (hg.deriv x))

theorem PosTo.sq (hf : PosTo n f) : PosTo n (f^2) := by rw [pow_two]; exact hf.mul hf

theorem posTo_one : PosTo n (1 : Jet V) := by
  intro w _
  cases w <;> simp

theorem posTo_zero : PosTo n (0 : Jet V) := fun _ _ => le_rfl

theorem PosTo.keep_of (hf : PosTo n f) (K : Set V) : PosTo n (keep K f) := by
  intro w hw
  rw [keep_val]
  split
  · exact hf w hw
  · exact le_rfl

theorem PosTo.geometric (hf : PosTo n f) : PosTo n (inv1 (1-f)) := by
  have hm (m : ℕ) : PosTo n (solve (1-f) m) := by
    induction m with
    | zero => exact posTo_one
    | succ m ih =>
      rw [solve,sub_sub_cancel]
      exact posTo_one.add (hf.mul ih)
  exact fun w hw => hm w.length w hw

theorem PosTo.quotient {h : Jet V} (hf : PosTo n f) (hg : PosTo n g)
    (hf₀ : f [] = 0) (he : (1-f) * h = g) : PosTo n h := by
  have h₀ : (1-f) [] = 1 := by simp [hf₀]
  have hm : h = inv1 (1-f) * g := by rw [← he,← mul_assoc,inv1_mul h₀,one_mul]
  rw [hm]
  exact hf.geometric.mul hg

end
end IsingCurrent.CJN.Jet
