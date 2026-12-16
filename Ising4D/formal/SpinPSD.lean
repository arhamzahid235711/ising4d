import Ising4D.formal.HalfSpin

/-!
# Positive reflected quadratic forms on a finite Ising graph

The two conditional half-spin sums give the same function of the spins
on the fixed plane. This gives a sum of squares for any real-valued
observable of the spins on one closed side, including signed tests.
-/

namespace IsingCurrent.Mirror
noncomputable section
open CurrentSwitch Finset

variable {V E ι : Type*} (R : Mirror V) (G : Bonds E V)
  [Fintype E] [DecidableEq V] [Fintype V] {J : E → ℝ}

theorem reflected_sum (h : R.Symmetric G J)
    (hs : ∀ e, R.Separated (G.left e) (G.right e))
    (f : Bits V → ℝ) (hf : ∀ σ τ, (∀ x, 0 ≤ R.height x → σ x = τ x) → f σ = f τ) :
    0 ≤ ∑ σ : Bits V, spinWeight G J σ * (f σ * f (σ ∘ R.reflect)) := by
  apply R.of_join_nonneg
  intro α
  let q := fun γ : Bits V => Real.exp (energy G J (R.join α γ γ)/2) * f (R.join α γ γ)
  refine (sq_nonneg (∑ γ, q γ)).trans_eq ?_
  rw [pow_two,sum_mul]
  refine sum_congr rfl fun γ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun η _ => ?_
  rw [R.join_weight G h hs, R.join_flip,
    hf (R.join α γ η) (R.join α γ γ) (fun x hx => R.join_pos hx _ _ _),
    hf (R.join α η γ) (R.join α η η) (fun x hx => R.join_pos hx _ _ _)]
  unfold q
  ring

theorem reflected_psd (h : R.Symmetric G J)
    (hs : ∀ e, R.Separated (G.left e) (G.right e))
    [Fintype ι] (a : ι → V) (c : ι → ℝ) (ha : ∀ i, 0 ≤ R.height (a i)) :
    0 ≤ ∑ i, ∑ j, c i * c j * correlation G J (pair (a i) (R.reflect (a j))) := by
  let f := fun σ : Bits V => ∑ i, c i * sign (σ (a i))
  have hf : ∀ σ τ, (∀ x, 0 ≤ R.height x → σ x = τ x) → f σ = f τ := by
    intro σ τ hst
    exact sum_congr rfl fun i _ => by rw [hst _ (ha i)]
  refine (div_nonneg (R.reflected_sum G h hs f hf) (spinPartition_pos G J).le).trans_eq ?_
  simp only [correlation_eq_spinSum, spinSum, character_pair, ← mul_div_assoc,
    div_eq_mul_inv]

  simp only [f,Function.comp_apply,Finset.sum_mul_sum]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun σ _ => ?_
  ring

end
end IsingCurrent.Mirror
