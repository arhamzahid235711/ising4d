import Ising4D.formal.MirrorEnergy

/-!
# Conditioning on spins in a separating plane

We use three independent full spin assignments. The first supplies
the fixed plane, the second the positive side, and the last supplies
the negative side after reflection. Unused bits introduce only a
constant multiplicity, proved by translation of the bit assignments.
For a symmetric energy with no bond between the two open sides,
the spin weight then factors exactly.
-/

namespace IsingCurrent.Mirror
noncomputable section
open CurrentSwitch Finset

variable {V E : Type*} (R : Mirror V)

def Separated (x y : V) : Prop :=
  (0 ≤ R.height x ∧ 0 ≤ R.height y) ∨ (R.height x ≤ 0 ∧ R.height y ≤ 0)

def join (α γ η : Bits V) : Bits V := fun x =>
  if 0 < R.height x then γ x else if R.height x < 0 then η (R.reflect x) else α x

theorem join_flip (α γ η : Bits V) : R.join α γ η ∘ R.reflect = R.join α η γ := by
  funext x
  simp only [Function.comp_apply,join,R.neg,R.twice_apply]
  split_ifs <;> first | rfl | omega | exact congrArg α (R.plane x (by omega))

theorem join_pos {x : V} (hx : 0 ≤ R.height x) (α γ η : Bits V) :
    R.join α γ η x = R.join α γ γ x := by
  simp [join,not_lt.mpr hx]

theorem join_neg {x : V} (hx : R.height x ≤ 0) (α γ η : Bits V) :
    R.join α γ η x = R.join α η η x := by
  simp [join,not_lt.mpr hx]

theorem join_shift (α γ η σ : Bits V) :
    R.join (σ+α) (σ+γ) (σ ∘ R.reflect + η) = σ + R.join α γ η := by
  funext x
  simp only [join,Pi.add_apply,Function.comp_apply,R.twice_apply]
  split_ifs <;> rfl

theorem of_join_nonneg [DecidableEq V] [Fintype V] (f : Bits V → ℝ)
    (h : ∀ α : Bits V, 0 ≤ ∑ γ : Bits V, ∑ η : Bits V, f (R.join α γ η)) :
    0 ≤ ∑ σ, f σ := by
  let T := Bits V × Bits V × Bits V
  let u : T → Bits V := fun t => R.join t.1 t.2.1 t.2.2
  have he (σ : Bits V) : ∑ t : T, f (σ + u t) = ∑ t : T, f (u t) := by
    let b : T := (σ,σ,σ ∘ R.reflect)
    refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun t => ?_
    exact congrArg f (R.join_shift t.1 t.2.1 t.2.2 σ).symm
  have hp : 0 ≤ ∑ σ : Bits V, ∑ t : T, f (σ + u t) := by
    refine sum_nonneg fun σ _ => ?_
    rw [he]
    change 0 ≤ ∑ t : Bits V × Bits V × Bits V, f (R.join t.1 t.2.1 t.2.2)
    simp only [Fintype.sum_prod_type]
    exact sum_nonneg fun α _ => h α
  rw [sum_comm] at hp
  have he' (t : T) : ∑ σ, f (σ + u t) = ∑ σ, f σ :=
    Equiv.sum_comp (Equiv.addRight (u t)) f
  simp only [he',sum_const,card_univ,nsmul_eq_mul] at hp
  exact nonneg_of_mul_nonneg_right hp
    (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card T : ℝ))

variable (G : Bonds E V) [Fintype E] {J : E → ℝ}

theorem join_energy (h : R.Symmetric G J)
    (hs : ∀ e, R.Separated (G.left e) (G.right e)) (α γ η : Bits V) :
    energy G J (R.join α γ η) = energy G J (R.join α γ γ)/2 + energy G J (R.join α η η)/2 := by
  have h₁ := h (R.join α γ η)
  rw [R.join_flip] at h₁
  suffices energy G J (R.join α γ η) + energy G J (R.join α η γ) =
      energy G J (R.join α γ γ) + energy G J (R.join α η η) by linarith
  unfold energy
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases hs e with ⟨hl,hr⟩|⟨hl,hr⟩
  · rw [R.join_pos hl α γ η,R.join_pos hr α γ η,R.join_pos hl α η γ,R.join_pos hr α η γ]
  · rw [R.join_neg hl α γ η,R.join_neg hr α γ η,R.join_neg hl α η γ,R.join_neg hr α η γ,
        add_comm]

theorem join_weight (h : R.Symmetric G J)
    (hs : ∀ e, R.Separated (G.left e) (G.right e)) (α γ η : Bits V) :
    spinWeight G J (R.join α γ η) =
      Real.exp (energy G J (R.join α γ γ)/2) * Real.exp (energy G J (R.join α η η)/2) := by
  rw [spinWeight,R.join_energy G h hs,Real.exp_add]

end
end IsingCurrent.Mirror
