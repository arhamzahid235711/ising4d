import Ising4D.formal.Switch
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Ising signs and characters

A spin configuration is encoded by one bit per vertex. A source mask is
a second bit vector. The parity character of a source mask is the product
of its spins. Its sum over all configurations vanishes except at zero.
-/

namespace IsingCurrent
noncomputable section

open CurrentSwitch Finset

def sign (x : Fin 2) : ℝ := if x = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := if_pos rfl

@[simp] theorem sign_one : sign 1 = -1 := if_neg (by decide)

theorem sign_cases (x : Fin 2) : sign x = 1 ∨ sign x = -1 := by
  unfold sign
  split <;> simp

theorem sign_add (x y : Fin 2) : sign (x+y) = sign x * sign y := by
  have h : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  rcases h x with rfl|rfl <;> rcases h y with rfl|rfl <;>
    simp [show (1 : Fin 2) + 1 = 0 by decide]

variable {V : Type*} [Fintype V]

def character (A σ : Bits V) : ℝ := ∏ v, sign (A v * σ v)

@[simp] theorem character_zero (σ : Bits V) : character 0 σ = 1 := by
  simp [character]

theorem character_comm (A σ : Bits V) : character A σ = character σ A :=
  prod_congr rfl fun v _ => by rw [mul_comm]

theorem character_add (A B σ : Bits V) :
    character (A+B) σ = character A σ * character B σ := by
  simp only [character, Pi.add_apply, add_mul, sign_add, prod_mul_distrib]

theorem character_add_spin (A σ τ : Bits V) :
    character A (σ+τ) = character A σ * character A τ := by
  rw [character_comm, character_add, character_comm σ, character_comm τ]

theorem character_nsmul (A σ : Bits V) (k : ℕ) :
    character (k • A) σ = character A σ ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, character_add, ih, pow_succ]

theorem character_sum {ι : Type*} (s : Finset ι) (f : ι → Bits V) (σ : Bits V) :
    character (∑ i ∈ s, f i) σ = ∏ i ∈ s, character (f i) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, character_add, ih]

theorem character_square (A σ : Bits V) : character A σ * character A σ = 1 := by
  have h : A + A = 0 := by simpa using CurrentSwitch.add_cancel 0 A
  rw [← character_add, h, character_zero]

theorem character_abs (A σ : Bits V) : |character A σ| = 1 := by
  have h : (character A σ - 1) * (character A σ + 1) = 0 := by
    linarith [character_square A σ]
  rcases mul_eq_zero.mp h with h|h
  · rw [sub_eq_zero.mp h, abs_one]
  · rw [show character A σ = -1 by linarith, abs_neg, abs_one]

variable [DecidableEq V]

theorem character_single (v : V) (σ : Bits V) :
    character (fun w => if w = v then 1 else 0) σ = sign (σ v) := by
  unfold character
  rw [prod_eq_single v]
  · simp
  · intro w _ hw
    simp [hw]
  · simp

theorem sum_character (A : Bits V) :
    ∑ σ : Bits V, character A σ = if A = 0 then (Fintype.card (Bits V) : ℝ) else 0 := by
  classical
  by_cases h : A = 0
  · simp [h]
  rw [if_neg h]
  obtain ⟨v,hv⟩ := Function.ne_iff.mp h
  let t : Bits V := fun w => if w = v then 1 else 0
  have ht : character A t = -1 := by
    rw [character_comm, character_single]
    exact if_neg hv
  have hneg (σ : Bits V) : character A (toggle t σ) = - character A σ := by
    change character A (σ + t) = _
    rw [character_add_spin, ht, mul_neg_one]
  have he := (toggle t).sum_comp (character A)
  simp only [hneg, sum_neg_distrib] at he
  linarith

theorem sum_character_mul (A B : Bits V) :
    ∑ σ : Bits V, character A σ * character B σ =
      if A = B then (Fintype.card (Bits V) : ℝ) else 0 := by
  have he : A + B = 0 ↔ A = B := by
    constructor
    · intro h
      rw [← CurrentSwitch.add_cancel A B, h, zero_add]
    · rintro rfl
      simpa using CurrentSwitch.add_cancel 0 A
  simp only [← character_add, sum_character, he]

end
end IsingCurrent
