import Ising4D.formal.JetOrder

/-!
# Parity and one distinguished product term

Multiplication adds the two parity offsets, and inversion preserves
even parity. For nonnegative factors it is legitimate to retain just
the allocation sending every occurrence to the first factor.
-/

namespace IsingCurrent.CJN.Jet
noncomputable section

variable {V : Type*} {f g : Jet V} {d e : ℕ}

theorem Parity.mul (hf : Parity d f) (hg : Parity e g) : Parity (d+e) (f*g) := by
  intro w hw
  induction w generalizing f g d e with
  | nil =>
    simp only [List.length_nil] at hw
    by_cases hd : (0 + d) % 2 = 0
    · rw [mul_nil,hg [] (by simp only [List.length_nil]; omega),mul_zero]
    · rw [mul_nil,hf [] hd,zero_mul]
  | cons x w ih =>
    simp only [List.length_cons] at hw
    rw [mul_cons,ih (hf.deriv x) hg (by omega),ih hf (hg.deriv x) (by omega),zero_add]

theorem Parity.add (hf : Parity d f) (hg : Parity d g) : Parity d (f+g) := by
  intro w hw
  rw [val_add,hf w hw,hg w hw,zero_add]

theorem Parity.sub (hf : Parity d f) (hg : Parity d g) : Parity d (f-g) := by
  intro w hw
  rw [val_sub,hf w hw,hg w hw,sub_self]

theorem Parity.neg (hf : Parity d f) : Parity d (-f) := by
  intro w hw
  rw [val_neg,hf w hw,neg_zero]

theorem parity_one : Parity 0 (1 : Jet V) := by
  intro w hw
  cases w <;> simp_all

theorem Parity.inv (hf : Parity 0 f) : Parity 0 (inv1 f) := by
  have hs (n : ℕ) : Parity 0 (solve f n) := by
    induction n with
    | zero => exact parity_one
    | succ n ih => exact parity_one.add ((parity_one.sub hf).mul ih)
  exact fun w hw => hs w.length w hw

theorem PosTo.mul_lower {n : ℕ} (hf : PosTo n f) (hg : PosTo n g)
    (w : List V) (hw : w.length ≤ n) : f w * g [] ≤ (f*g) w := by
  induction w generalizing n f with
  | nil => exact le_rfl
  | cons x w ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      have h : w.length ≤ n := by simpa using hw
      rw [mul_cons]
      exact (ih (hf.deriv x) (hg.restrict n.le_succ) h).trans
        (le_add_of_nonneg_right (((hf.restrict n.le_succ).mul (hg.deriv x)) w h))

end
end IsingCurrent.CJN.Jet
