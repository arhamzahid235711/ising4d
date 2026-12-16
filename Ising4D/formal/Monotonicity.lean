import Ising4D.formal.Spin
import Ising4D.formal.Deletion
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Ring

/-!
# Increasing any set of ferromagnetic couplings

Expand the increment of the spin Boltzmann factor in a fresh current.
Griffiths' product comparison from the switch applies term by term.
There is no assumption on the size or support of the increment.
-/

namespace IsingCurrent
noncomputable section

open CurrentSwitch Finset

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J K : E → ℝ)

omit [DecidableEq V] [Fintype V] in
theorem spinWeight_add (σ : Bits V) :
    spinWeight G (J + K) σ = spinWeight G J σ * spinWeight G K σ := by
  simp only [spinWeight, energy, Pi.add_apply, add_mul, sum_add_distrib, Real.exp_add]

theorem hasSum_spinSum_add (A : Bits V) :
    HasSum (fun n => weight K n * spinSum G J (A + G.boundary n))
      (spinSum G (J + K) A) := by
  have h := hasSum_sum (s := (univ : Finset (Bits V)))
    (f := fun σ n => spinWeight G J σ * character A σ *
      (weight K n * character (G.boundary n) σ))
    (a := fun σ => spinWeight G J σ * character A σ * spinWeight G K σ)
    (fun σ _ => (hasSum_spinWeight G K σ).mul_left (spinWeight G J σ * character A σ))
  have he : spinSum G (J+K) A =
      ∑ σ, spinWeight G J σ * character A σ * spinWeight G K σ := by
    unfold spinSum
    refine sum_congr rfl fun σ _ => ?_
    rw [spinWeight_add]
    ring
  rw [he]
  refine h.congr_fun fun n => ?_
  rw [spinSum, Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [character_add]
  ring

theorem correlation_mono (A : Bits V) (hJ : ∀ e, 0 ≤ J e) (hJK : J ≤ K) :
    correlation G J A ≤ correlation G K A := by
  let D := K - J
  have hD (e : E) : 0 ≤ D e := sub_nonneg.mpr (hJK e)
  have h0 := (hasSum_spinSum_add G J D 0).mul_left (correlation G J A)
  have h1 := hasSum_spinSum_add G J D A
  have h : correlation G J A * spinSum G (J+D) 0 ≤ spinSum G (J+D) A := by
    apply hasSum_le _ h0 h1
    intro n
    rw [zero_add, spinSum_eq_correlation, spinSum_eq_correlation]
    calc
      _ = weight D n * (correlation G J A * correlation G J (G.boundary n) *
          spinPartition G J) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (griffiths G J A _ hJ) (spinPartition_pos G J).le)
        (weight_nonneg D hD n)
  rw [show J+D = K from add_sub_cancel _ _, spinSum_zero] at h
  rw [correlation_eq_spinSum G K, le_div_iff₀ (spinPartition_pos G K)]
  exact h

/-- The two-point function in any induced complement is increasing in
the background couplings, even for repeated or removed terminals. -/
theorem remaining_mono (S : Set V) (x y : V)
    (hJ : ∀ e, 0 ≤ J e) (hJK : J ≤ K) :
    remaining G J S x y ≤ remaining G K S x y := by
  unfold remaining
  split
  · exact le_rfl
  · apply correlation_mono _ _ _ _ (eraseSites_nonneg G S J hJ)
    intro e
    by_cases he : incident G S e
    · simp [eraseSites, eraseBonds, replaceOn, he]
    · simpa [eraseSites, eraseBonds, replaceOn, he] using hJK e

end
end IsingCurrent
