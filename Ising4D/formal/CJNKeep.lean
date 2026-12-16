import Ising4D.formal.CJNRotate

/-!
# Setting selected field variables to zero

At a deleted site all labels are forbidden, including two equal
occurrences which would be invisible in a parity mask.
-/

namespace IsingCurrent.CJN.Jet
noncomputable section
open scoped Classical
variable {V : Type*} (K : Set V)

def keep (f : Jet V) : Jet V :=
  ⟨fun w => if ∀ i ∈ w, i ∉ K then f w else 0⟩

theorem keep_val (f : Jet V) (w : List V) :
    keep K f w = if ∀ i ∈ w, i ∉ K then f w else 0 := rfl

@[simp] theorem keep_nil (f : Jet V) : keep K f [] = f [] := by simp [keep]

theorem D_keep_in {x : V} (hx : x ∈ K) (f : Jet V) : D x (keep K f) = 0 := by
  ext w
  simp [D_val,keep_val,hx]

theorem D_keep_out {x : V} (hx : x ∉ K) (f : Jet V) :
    D x (keep K f) = keep K (D x f) := by
  ext w
  simp [D_val,keep_val,hx]

theorem keep_mul (f g : Jet V) : keep K (f*g) = keep K f * keep K g := by
  ext w
  induction w generalizing f g with
  | nil => simp
  | cons x w ih =>
    rw [← D_val,← D_val x (keep K f * keep K g),D_mul]
    by_cases hx : x ∈ K
    · simp only [D_keep_in K hx,zero_mul,mul_zero,zero_add]
    · rw [D_keep_out K hx,D_keep_out K hx,D_keep_out K hx,D_mul,val_add,← ih,← ih]
      simp only [keep_val,val_add]
      split <;> simp

theorem keep_one : keep K (1 : Jet V) = 1 := by
  ext w
  cases w <;> simp [keep_val]

theorem keep_neg (f : Jet V) : keep K (-f) = -keep K f := by
  ext w
  simp only [keep_val,val_neg]
  split <;> simp

theorem keep_inv {f : Jet V} (hf : f [] = 1) :
    keep K (inv1 f) = inv1 (keep K f) := by
  have hm : keep K f [] = 1 := by simp [hf]
  apply cancel hm
  rw [← keep_mul,mul_inv1 hm,mul_inv1 hf,keep_one]

theorem keep_rot (d : ℕ) (f : Jet V) : keep K (rot d f) = rot d (keep K f) := by
  ext w
  simp only [rot_val,keep_val]
  split <;> simp

theorem Parity.keep_of {d : ℕ} {f : Jet V} (hf : Parity d f) :
    Parity d (keep K f) := by
  intro w hw
  simp [keep_val,hf w hw]

theorem Sym.keep_of {f : Jet V} (hf : Sym f) : Sym (keep K f) := by
  intro u v h
  have he : (∀ i ∈ u, i ∉ K) ↔ (∀ i ∈ v, i ∉ K) :=
    ⟨fun t i hi => t i (h.mem_iff.mpr hi),fun t i hi => t i (h.mem_iff.mp hi)⟩
  simp only [keep_val,hf h,he]

end
end IsingCurrent.CJN.Jet
