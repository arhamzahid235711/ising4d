import Ising4D.formal.CJNJet

/-!
# Division of labelled jets with constant coefficient one

The recursion u ↦ 1 + (1−f)u gains one exact coefficient at a time.
The inverse in a word of length n is its n-th iterate starting at 1.
The proof uses only finitely many terms for each word.
-/

namespace IsingCurrent.CJN.Jet
noncomputable section

variable {V : Type*}

theorem mul_val_congr (f g h : Jet V) (w : List V)
    (he : ∀ z : List V, z.length ≤ w.length → g z = h z) : (f*g) w = (f*h) w := by
  induction w generalizing f g h with
  | nil => rw [mul_nil,mul_nil,he [] le_rfl]
  | cons x w ih =>
    rw [mul_cons,mul_cons,ih (D x f) g h (fun z hz => he z (by simp; omega))]
    rw [ih f (D x g) (D x h) (fun z hz => he (x :: z) (by simpa))]

theorem mul_val_short (f g h : Jet V) (w : List V) (hf : f [] = 0)
    (he : ∀ z : List V, z.length < w.length → g z = h z) : (f*g) w = (f*h) w := by
  induction w generalizing g h with
  | nil => simp [hf]
  | cons x w ih =>
    rw [mul_cons,mul_cons,mul_val_congr (D x f) g h w (fun z hz => he z (by simp; omega))]
    rw [ih (D x g) (D x h) (fun z hz => he (x :: z) (by simpa))]

def solve (f : Jet V) : ℕ → Jet V
  | 0 => 1
  | n+1 => 1 + (1-f) * solve f n

theorem solve_nil (f : Jet V) (hf : f [] = 1) (n : ℕ) : solve f n [] = 1 := by
  cases n <;> simp [solve,hf]

theorem solve_stable (f : Jet V) (hf : f [] = 1) (w : List V) (n m : ℕ)
    (hn : w.length ≤ n) (hm : w.length ≤ m) : solve f n w = solve f m w := by
  induction n generalizing w m with
  | zero =>
    have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst w
    rw [solve_nil f hf, solve_nil f hf]
  | succ n ih =>
    cases m with
    | zero =>
      have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hm)
      subst w
      rw [solve_nil f hf, solve_nil f hf]
    | succ m =>
      rw [solve,solve,val_add,val_add]
      congr 1
      exact mul_val_short _ _ _ _ (by simp [hf]) (fun z hz => ih z m (by omega) (by omega))

def inv1 (f : Jet V) : Jet V := ⟨fun w => solve f w.length w⟩

theorem inv1_fixed (f : Jet V) (hf : f [] = 1) : inv1 f = 1 + (1-f)*inv1 f := by
  ext w
  change solve f w.length w = _
  rw [solve_stable f hf w w.length (w.length+1) le_rfl (by omega),solve,val_add,val_add]
  congr 1
  exact mul_val_congr _ _ _ _ fun z hz => solve_stable f hf z _ z.length hz le_rfl

theorem mul_inv1 {f : Jet V} (hf : f [] = 1) : f * inv1 f = 1 := by
  have he := inv1_fixed f hf
  rw [sub_mul,one_mul,← add_sub_assoc] at he
  rw [eq_sub_iff_add_eq,add_comm 1,add_right_inj] at he
  exact he

theorem inv1_mul {f : Jet V} (hf : f [] = 1) : inv1 f * f = 1 :=
  (mul_comm _ _).trans (mul_inv1 hf)

@[simp] theorem inv1_nil (f : Jet V) : inv1 f [] = 1 := rfl

theorem cancel {f g h : Jet V} (hf : f [] = 1) (he : f*g = f*h) : g = h := by
  have ha := congrArg (fun z => inv1 f * z) he
  simpa only [← mul_assoc, inv1_mul hf, one_mul] using ha

theorem D_inv1 {f : Jet V} (hf : f [] = 1) (x : V) :
    D x (inv1 f) = - D x f * inv1 f * inv1 f := by
  apply cancel hf
  have he := congrArg (D x) (mul_inv1 hf)
  rw [D_mul,D_one,add_eq_zero_iff_eq_neg] at he
  calc
    _ = -(D x f * inv1 f) := by rw [he,neg_neg]
    _ = -(D x f * inv1 f) * (f * inv1 f) := by rw [mul_inv1 hf,mul_one]
    _ = _ := by ring

/-- Recovering the derivative of h/f from a multiplicative equation. -/
theorem D_div {f h : Jet V} (hf : f [] = 1) (x : V) :
    D x (h * inv1 f) = D x h * inv1 f - (h * inv1 f) * (D x f * inv1 f) := by
  rw [D_mul,D_inv1 hf]
  ring

end
end IsingCurrent.CJN.Jet
