import Ising4D.formal.Characters
import Ising4D.formal.Visit

/-!
# The zero-field spin measure and its current expansion

Each unoriented bond label contributes once. The finite spin sum has
counting measure, so the spin partition function is 2^|V| times the
sourceless current sum. No positivity assumption is needed for the
expansion. The proof uses absolute factorial summability on every bond
and finite Walsh orthogonality.
-/

namespace IsingCurrent
noncomputable section

open CurrentSwitch Finset

variable {E V : Type*} [Fintype E] [DecidableEq V]

theorem Bonds.boundary_as_sum (G : Bonds E V) (n : Counts E) :
    G.boundary n = ∑ e, n e • pair (G.left e) (G.right e) := by
  funext v
  rw [Bonds.boundary, Bonds.inc, sum_filter, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  rw [endpoint_bit, Pi.smul_apply, nsmul_eq_mul]
  simp only [pair, Pi.add_apply, site, mul_add, mul_ite, mul_one, mul_zero]

variable [Fintype V]

theorem character_site (v : V) (σ : Bits V) :
    character (site v) σ = sign (σ v) := character_single v σ

theorem character_pair (x y : V) (σ : Bits V) :
    character (pair x y) σ = sign (σ x) * sign (σ y) := by
  rw [pair, character_add, character_site, character_site]

theorem character_boundary (G : Bonds E V) (n : Counts E) (σ : Bits V) :
    character (G.boundary n) σ =
      ∏ e, (sign (σ (G.left e)) * sign (σ (G.right e))) ^ n e := by
  rw [G.boundary_as_sum, character_sum]
  simp only [character_nsmul, character_pair]

def energy (G : Bonds E V) (J : E → ℝ) (σ : Bits V) : ℝ :=
  ∑ e, J e * (sign (σ (G.left e)) * sign (σ (G.right e)))

def spinWeight (G : Bonds E V) (J : E → ℝ) (σ : Bits V) : ℝ :=
  Real.exp (energy G J σ)

def spinSum (G : Bonds E V) (J : E → ℝ) (A : Bits V) : ℝ :=
  ∑ σ, spinWeight G J σ * character A σ

def spinPartition (G : Bonds E V) (J : E → ℝ) : ℝ :=
  ∑ σ, spinWeight G J σ

def spinProb (G : Bonds E V) (J : E → ℝ) (σ : Bits V) : ℝ :=
  spinWeight G J σ / spinPartition G J

def spinExpectation (G : Bonds E V) (J : E → ℝ) (f : Bits V → ℝ) : ℝ :=
  ∑ σ, spinProb G J σ * f σ

variable (G : Bonds E V) (J : E → ℝ)

omit [DecidableEq V] [Fintype V] in
theorem spinWeight_pos (σ : Bits V) : 0 < spinWeight G J σ :=
  Real.exp_pos _

theorem spinPartition_pos : 0 < spinPartition G J :=
  sum_pos (fun σ _ => spinWeight_pos G J σ) univ_nonempty

theorem spinProb_pos (σ : Bits V) : 0 < spinProb G J σ :=
  div_pos (spinWeight_pos G J σ) (spinPartition_pos G J)

theorem spinProb_sum : ∑ σ, spinProb G J σ = 1 := by
  unfold spinProb
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (spinPartition_pos G J).ne'

theorem spinSum_zero : spinSum G J 0 = spinPartition G J := by
  simp [spinSum, spinPartition]

theorem hasSum_spinWeight (σ : Bits V) :
    HasSum (fun n => weight J n * character (G.boundary n) σ) (spinWeight G J σ) := by
  let K := fun e => J e * (sign (σ (G.left e)) * sign (σ (G.right e)))
  rw [spinWeight, energy, Real.exp_sum]
  apply (hasSum_weight K).congr_fun
  intro n
  rw [character_boundary, weight, weight, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  simp only [K, mul_pow, div_mul_eq_mul_div]

/-- Spin numerator and source partition function including the exact
counting-measure factor. The summation is over all counts. -/
theorem spinSum_eq (A : Bits V) :
    spinSum G J A = (Fintype.card (Bits V) : ℝ) * Z G J A := by
  have h := hasSum_sum (s := (univ : Finset (Bits V)))
    (f := fun σ n => weight J n * character (G.boundary n) σ * character A σ)
    (a := fun σ => spinWeight G J σ * character A σ)
    (fun σ _ => (hasSum_spinWeight G J σ).mul_right (character A σ))
  have h' := (summable_mass G J A).hasSum.mul_left (Fintype.card (Bits V) : ℝ)
  apply h.unique
  refine h'.congr_fun fun n => ?_
  simp only [mul_assoc, ← Finset.mul_sum, sum_character_mul]
  by_cases hn : G.boundary n = A
  · simp [mass, hn, mul_comm]
  · simp [mass, hn]

theorem spinPartition_eq :
    spinPartition G J = (2:ℝ) ^ Fintype.card V * Z G J 0 := by
  rw [← spinSum_zero, spinSum_eq]
  simp [Bits, Fintype.card_fun]

theorem spinExpectation_character (A : Bits V) :
    spinExpectation G J (character A) = spinSum G J A / spinPartition G J := by
  unfold spinExpectation spinProb spinSum
  simp only [div_mul_eq_mul_div, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_right_comm]

/-- The physical expectation equals the current correlation. -/
theorem spin_current (A : Bits V) :
    spinExpectation G J (character A) = correlation G J A := by
  rw [spinExpectation_character, ← spinSum_zero, spinSum_eq, spinSum_eq]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

theorem twoPoint_current (x y : V) :
    spinExpectation G J (fun σ => sign (σ x) * sign (σ y)) =
      correlation G J (pair x y) := by
  rw [← spin_current G J]
  simp only [spinExpectation, character_pair]

theorem correlation_eq_spinSum (A : Bits V) :
    correlation G J A = spinSum G J A / spinPartition G J := by
  rw [← spin_current, spinExpectation_character]

theorem spinSum_eq_correlation (A : Bits V) :
    spinSum G J A = correlation G J A * spinPartition G J :=
  ((eq_div_iff (spinPartition_pos G J).ne').mp (correlation_eq_spinSum G J A)).symm

theorem abs_correlation_le_one (A : Bits V) : |correlation G J A| ≤ 1 := by
  rw [← spin_current, spinExpectation]
  apply (abs_sum_le_sum_abs _ _).trans
  have hp (σ : Bits V) : |spinProb G J σ| = spinProb G J σ := abs_of_pos (spinProb_pos G J σ)
  simp only [abs_mul, character_abs, mul_one, hp, spinProb_sum, le_refl]

end
end IsingCurrent
