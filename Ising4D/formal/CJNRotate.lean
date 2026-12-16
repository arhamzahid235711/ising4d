import Ising4D.formal.CJNSymmetry
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Imaginary-field signs on even and odd derivatives

Give each jet an additional number d of distinguished insertions.
On words of even total size multiply by i^(length+d), written
as a real sign. This operation commutes with allocation of labels
between two homogeneous factors.
-/

namespace IsingCurrent.CJN.Jet
noncomputable section
open Finset
variable {V I : Type*} {d e : ℕ} {f g : Jet V}

def Parity (d : ℕ) (f : Jet V) : Prop :=
  ∀ w : List V, (w.length + d) % 2 ≠ 0 → f w = 0

def rot (d : ℕ) (f : Jet V) : Jet V :=
  ⟨fun w => (-1 : ℝ)^((w.length + d)/2) * f w⟩

theorem rot_val (d : ℕ) (f : Jet V) (w : List V) :
    rot d f w = (-1 : ℝ)^((w.length + d)/2) * f w := rfl

theorem Parity.deriv (hf : Parity d f) (x : V) : Parity (d+1) (D x f) := by
  intro w h
  exact hf (x::w) (by simp only [List.length_cons]; omega)

theorem Parity.rotated (hf : Parity d f) : Parity d (rot d f) := by
  intro w h
  rw [rot_val,hf w h,mul_zero]

theorem Sym.rotated (hf : Sym f) (d : ℕ) : Sym (rot d f) := by
  intro u v huv
  rw [rot_val,rot_val,hf huv,huv.length_eq]

theorem rot_sub (d : ℕ) (f g : Jet V) : rot d (f-g) = rot d f - rot d g := by
  ext w
  rw [rot_val,val_sub,val_sub,rot_val,rot_val,mul_sub]

theorem rot_sum (d : ℕ) (s : Finset I) (F : I → Jet V) :
    rot d (∑ i ∈ s, F i) = ∑ i ∈ s, rot d (F i) := by
  ext w
  simp only [rot_val,val_sum,mul_sum]

theorem rot_scale (d : ℕ) (a : ℝ) (f : Jet V) :
    rot d (C a * f) = C a * rot d f := by
  ext w
  rw [rot_val,C_mul,C_mul,rot_val]
  ring

theorem rot_two (d : ℕ) (f : Jet V) : rot (d+2) f = -rot d f := by
  ext w
  rw [rot_val,val_neg,rot_val,show (w.length+(d+2))/2 = (w.length+d)/2+1 by omega,
    pow_succ]
  ring

theorem D_rot (x : V) (d : ℕ) (f : Jet V) :
    D x (rot d f) = rot (d+1) (D x f) := by
  ext w
  rw [D_val,rot_val,rot_val,D_val,List.length_cons,
    show w.length+1+d = w.length+(d+1) by omega]

theorem rot_mul (hf : Parity d f) (hg : Parity e g) :
    rot (d+e) (f*g) = rot d f * rot e g := by
  ext w
  induction w generalizing d e f g with
  | nil =>
    simp only [rot_val,mul_nil,List.length_nil,zero_add]
    by_cases hd : d % 2 = 0
    · by_cases he : e % 2 = 0
      · rw [show (d+e)/2 = d/2 + e/2 by omega,pow_add]
        ring
      · simp [hg [] (by simp only [List.length_nil,zero_add]; assumption)]
    · simp [hf [] (by simp only [List.length_nil,zero_add]; assumption)]
  | cons x w ih =>
    rw [← D_val,← D_val x (rot d f * rot e g),D_rot,D_mul,D_mul,D_rot,D_rot]
    have hi := ih (hf.deriv x) hg
    have hj := ih hf (hg.deriv x)
    rw [show d+1+e = d+e+1 by omega] at hi
    rw [← add_assoc] at hj
    rw [val_add,← hi,← hj]
    simp only [rot_val,val_add,mul_add]

end
end IsingCurrent.CJN.Jet
