import Ising4D.formal.Spin

/-!
# Sorting spins on the two sides of a mirror

For a reflection R, independently exchange the two spins on each orbit.
For fixed initial spins, recode the exchanges so the greater spin is
on the positive side when the exchange bit is zero. In the new bits the
odd part of each spin has a definite sign on each side of the mirror.
-/

namespace IsingCurrent
noncomputable section

open CurrentSwitch Finset

structure Mirror (V : Type*) where
  reflect : V → V
  height : V → ℤ
  twice : Function.Involutive reflect
  neg : ∀ x, height (reflect x) = -height x
  plane : ∀ x, height x = 0 → reflect x = x

namespace Mirror
variable {V : Type*} (R : Mirror V)

/-- The representative on the nonnegative side. -/
def rep (x : V) := if 0 ≤ R.height x then x else R.reflect x

theorem rep_pos {x : V} (hx : 0 ≤ R.height x) : R.rep x = x :=
  if_pos hx

@[simp] theorem twice_apply (x : V) : R.reflect (R.reflect x) = x := R.twice x

@[simp] theorem rep_reflect (x : V) : R.rep (R.reflect x) = R.rep x := by
  unfold rep
  rw [R.neg, R.twice_apply]
  rcases lt_trichotomy (R.height x) 0 with h | h | h
  · rw [if_pos (by omega), if_neg (by omega)]
  · simp only [R.plane x h, ite_self]
  · rw [if_neg (by omega), if_pos (by omega)]

def swap (η : Bits V) (σ : Bits V) : Bits V :=
  fun x => if η (R.rep x) = 0 then σ x else σ (R.reflect x)

theorem swap_twice (η : Bits V) : Function.Involutive (R.swap η) := by
  intro σ
  ext x
  simp only [swap, R.rep_reflect, R.twice_apply]
  split <;> simp_all

def mid (σ : Bits V) (x : V) : ℝ := (sign (σ x) + sign (σ (R.reflect x))) / 2

def oddPart (σ : Bits V) (x : V) : ℝ :=
  (sign (σ x) - sign (σ (R.reflect x))) / 2 * sign (σ (R.rep x))

@[simp] theorem mid_reflect (σ : Bits V) (x : V) :
    R.mid σ (R.reflect x) = R.mid σ x := by
  simp only [mid, R.twice_apply, add_comm]

@[simp] theorem oddPart_reflect (σ : Bits V) (x : V) :
    R.oddPart σ (R.reflect x) = - R.oddPart σ x := by
  simp only [oddPart, R.twice_apply, R.rep_reflect]
  ring

theorem oddPart_nonneg (σ : Bits V) {x : V} (hx : 0 ≤ R.height x) :
    0 ≤ R.oddPart σ x := by
  unfold oddPart
  rw [R.rep_pos hx]
  rcases sign_cases (σ x) with h|h <;>
    rcases sign_cases (σ (R.reflect x)) with k|k <;> norm_num [h,k]

theorem oddPart_nonpos (σ : Bits V) {x : V} (hx : R.height x ≤ 0) :
    R.oddPart σ x ≤ 0 := by
  have hn := R.oddPart_nonneg σ (x := R.reflect x) (by rw [R.neg]; omega)
  rwa [R.oddPart_reflect, neg_nonneg] at hn

theorem swap_sign (σ η : Bits V) (x : V) :
    sign (R.swap (η + σ) σ x) = R.mid σ x + R.oddPart σ x * sign (η (R.rep x)) := by
  have he : sign (η (R.rep x)) * sign (σ (R.rep x)) = sign ((η+σ) (R.rep x)) :=
    (sign_add _ _).symm
  unfold mid oddPart swap
  rw [mul_assoc, mul_comm (sign (σ (R.rep x))), he]
  split
  · rename_i h
    rw [h,sign_zero]
    ring
  · rename_i h
    rw [show sign ((η+σ) (R.rep x)) = -1 by exact if_neg h]
    ring

/-- On each bond the two ends must lie in a common closed half, or be
mirror images. The latter case contributes only a constant to the energy
of the exchange bits. -/
def Allowed (x y : V) : Prop :=
  (0 ≤ R.height x ∧ 0 ≤ R.height y) ∨
  (R.height x ≤ 0 ∧ R.height y ≤ 0) ∨ R.reflect x = y

theorem oddPart_mul (σ : Bits V) {x y : V} (h : R.Allowed x y)
    (hne : R.rep x ≠ R.rep y) : 0 ≤ R.oddPart σ x * R.oddPart σ y := by
  rcases h with h|h|h
  · exact mul_nonneg (R.oddPart_nonneg σ h.1) (R.oddPart_nonneg σ h.2)
  · exact mul_nonneg_of_nonpos_of_nonpos (R.oddPart_nonpos σ h.1) (R.oddPart_nonpos σ h.2)
  · exact (hne (by rw [← h,R.rep_reflect])).elim

end Mirror
end
end IsingCurrent
