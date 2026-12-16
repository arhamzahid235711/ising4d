import Ising4D.formal.CJNInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Symmetric field derivatives in the shuffle ring

Only jets invariant under permutations of the labelled word are used
for the spin functions. Repetition of sites is unrestricted.
-/

namespace IsingCurrent.CJN.Jet
noncomputable section
open Finset
variable {V I : Type*}

theorem val_sum (s : Finset I) (f : I → Jet V) (w : List V) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,val_add,ih]

theorem D_sum (x : V) (s : Finset I) (f : I → Jet V) :
    D x (∑ i ∈ s, f i) = ∑ i ∈ s, D x (f i) := by
  ext w
  simp only [D_val,val_sum]

theorem D_scale (x : V) (a : ℝ) (f : Jet V) :
    D x ((C a : Jet V) * f) = (C a : Jet V) * D x f := by
  rw [D_mul,D_C,zero_mul,zero_add]

theorem C_zero : (C 0 : Jet V) = 0 := by
  ext w
  cases w <;> rfl

theorem C_one : (C 1 : Jet V) = 1 := rfl

theorem C_mul_C (a b : ℝ) : (C a : Jet V) * C b = C (a*b) := by
  ext w
  cases w <;> simp [C_mul]

theorem C_sub (a b : ℝ) : (C (a-b) : Jet V) = C a - C b := by
  ext w
  cases w <;> simp

def Sym (f : Jet V) : Prop := ∀ ⦃u v : List V⦄, u.Perm v → f u = f v

theorem sym_C (a : ℝ) : Sym (C a : Jet V) := by
  intro u v h
  cases u <;> cases v <;> simp_all

theorem sym_one : Sym (1 : Jet V) := sym_C 1

variable {f g : Jet V}

theorem Sym.add (hf : Sym f) (hg : Sym g) : Sym (f+g) := by
  intro u v h
  rw [val_add,val_add,hf h,hg h]

theorem Sym.sub (hf : Sym f) (hg : Sym g) : Sym (f-g) := by
  intro u v h
  rw [val_sub,val_sub,hf h,hg h]

theorem Sym.neg (hf : Sym f) : Sym (-f) := by
  intro u v h
  rw [val_neg,val_neg,hf h]

theorem Sym.deriv (hf : Sym f) (x : V) : Sym (D x f) :=
  fun _ _ h => hf (List.Perm.cons x h)

theorem Sym.comm (hf : Sym f) (x y : V) : D x (D y f) = D y (D x f) :=
  ext fun w => hf (List.Perm.swap x y w)

theorem Sym.mul (hf : Sym f) (hg : Sym g) : Sym (f*g) := by
  intro u v h
  induction h generalizing f g with
  | nil => rfl
  | cons x h ih =>
    rw [mul_cons,mul_cons,ih (hf.deriv x) hg,ih hf (hg.deriv x)]
  | swap x y w =>
    simp only [mul_cons]
    rw [hf.comm x y,hg.comm x y]
    ring
  | trans h k ih ik => exact (ih hf hg).trans (ik hf hg)

theorem Sym.solve (hf : Sym f) (n : ℕ) : Sym (Jet.solve f n) := by
  induction n with
  | zero => exact sym_one
  | succ n ih => exact sym_one.add ((sym_one.sub hf).mul ih)

theorem Sym.inv (hf : Sym f) : Sym (inv1 f) := by
  intro u v h
  change Jet.solve f u.length u = Jet.solve f v.length v
  rw [h.length_eq]
  exact hf.solve _ h

end
end IsingCurrent.CJN.Jet
