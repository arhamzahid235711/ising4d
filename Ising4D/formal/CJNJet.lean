import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Labelled field coefficients

A jet records derivatives at zero, indexed by a word of sites. There
is no factorial divisor. Multiplication allocates each occurrence to
one factor, even if two letters coincide. Prepending a letter reads
a field derivative. Jet multiplication is commutative and satisfies
the exact Leibniz rule, without assuming any symmetry of the input
words or summing any infinite series.
-/

namespace IsingCurrent.CJN

noncomputable section

structure Jet (V : Type*) where
  val : List V → ℝ

namespace Jet

variable {V : Type*}

instance : CoeFun (Jet V) (fun _ => List V → ℝ) := ⟨Jet.val⟩
instance : Zero (Jet V) := ⟨⟨fun _ => 0⟩⟩
instance : Add (Jet V) := ⟨fun f g => ⟨fun w => f w + g w⟩⟩
instance : Neg (Jet V) := ⟨fun f => ⟨fun w => -f w⟩⟩

def C (a : ℝ) : Jet V := ⟨fun w => match w with
  | [] => a
  | _::_ => 0⟩

instance : One (Jet V) := ⟨C 1⟩

def D (x : V) (f : Jet V) : Jet V := ⟨fun w => f (x::w)⟩

def shuffle (f g : Jet V) : List V → ℝ
  | [] => f [] * g []
  | x::w => shuffle (D x f) g w + shuffle f (D x g) w

instance : Mul (Jet V) := ⟨fun f g => ⟨shuffle f g⟩⟩

@[ext] theorem ext {f g : Jet V} (h : ∀ w, f w = g w) : f = g := by
  cases f; cases g
  exact congrArg Jet.mk (funext h)

@[simp] theorem val_zero (w : List V) : (0 : Jet V) w = 0 := rfl
@[simp] theorem val_add (f g : Jet V) (w : List V) : (f+g) w = f w + g w := rfl
@[simp] theorem val_neg (f : Jet V) (w : List V) : (-f) w = -f w := rfl
@[simp] theorem C_nil (a : ℝ) : (C a : Jet V) [] = a := rfl
@[simp] theorem C_cons (a : ℝ) (x : V) (w : List V) : C a (x::w) = 0 := rfl
@[simp] theorem one_nil : (1 : Jet V) [] = 1 := rfl
@[simp] theorem one_cons (x : V) (w : List V) : (1 : Jet V) (x::w) = 0 := rfl
@[simp] theorem mul_nil (f g : Jet V) : (f*g) [] = f [] * g [] := rfl
theorem D_val (x : V) (f : Jet V) (w : List V) : D x f w = f (x::w) := rfl

@[simp] theorem D_zero (x : V) : D x 0 = 0 := rfl
@[simp] theorem D_one (x : V) : D x 1 = 0 := rfl
@[simp] theorem D_C (x : V) (a : ℝ) : D x (C a) = 0 := rfl
@[simp] theorem D_add (x : V) (f g : Jet V) : D x (f+g) = D x f + D x g := rfl
@[simp] theorem D_neg (x : V) (f : Jet V) : D x (-f) = -D x f := rfl
theorem D_mul (x : V) (f g : Jet V) : D x (f*g) = D x f * g + f * D x g := rfl
theorem mul_cons (x : V) (f g : Jet V) (w : List V) :
    (f*g) (x::w) = (D x f*g) w + (f*D x g) w := rfl

private theorem mul_flip (f g : Jet V) : f*g = g*f := by
  ext w
  induction w generalizing f g with
  | nil => simp [mul_comm]
  | cons x w ih =>
    rw [mul_cons,mul_cons,ih (D x f) g, ih f (D x g),add_comm]

private theorem mul_add_jet (f g h : Jet V) : f*(g+h) = f*g + f*h := by
  ext w
  induction w generalizing f g h with
  | nil => simp [mul_add]
  | cons x w ih =>
    simp only [val_add, mul_cons, D_add]
    rw [ih (D x f) g h,ih f (D x g) (D x h)]
    simp only [val_add]
    ring

private theorem add_mul_jet (f g h : Jet V) : (f+g)*h = f*h+g*h := by
  rw [mul_flip, mul_add_jet, mul_flip h f, mul_flip h g]

private theorem mul_assoc_jet (f g h : Jet V) : f*g*h = f*(g*h) := by
  ext w
  induction w generalizing f g h with
  | nil => simp [mul_assoc]
  | cons x w ih =>
    simp only [mul_cons, D_mul, add_mul_jet, mul_add_jet, val_add]
    rw [ih (D x f) g h,ih f (D x g) h,ih f g (D x h), add_assoc]

private theorem zero_mul_jet (f : Jet V) : 0*f = 0 := by
  ext w
  induction w generalizing f with
  | nil => simp
  | cons x w ih => simp only [mul_cons,D_zero,ih,val_zero,add_zero]

theorem C_mul (a : ℝ) (f : Jet V) (w : List V) : ((C a : Jet V) * f) w = a * f w := by
  induction w generalizing f with
  | nil => rfl
  | cons x w ih => rw [mul_cons,D_C,zero_mul_jet,val_zero,zero_add,ih,D_val]

instance : CommRing (Jet V) :=
  CommRing.ofMinimalAxioms
    (fun a b c => ext fun w => add_assoc (a w) (b w) (c w))
    (fun a => ext fun w => zero_add (a w))
    (fun a => ext fun w => neg_add_cancel (a w))
    mul_assoc_jet mul_flip
    (fun f => ext fun w => (C_mul 1 f w).trans (one_mul _))
    mul_add_jet

@[simp] theorem val_sub (f g : Jet V) (w : List V) : (f-g) w = f w - g w := by
  simp only [sub_eq_add_neg,val_add,val_neg]

@[simp] theorem D_sub (x : V) (f g : Jet V) : D x (f-g) = D x f - D x g := by
  simp only [sub_eq_add_neg,D_add,D_neg]

end Jet
end
end IsingCurrent.CJN
