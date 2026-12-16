import Ising4D.formal.Monotonicity

/-!
# Pinning spins to a common ghost

Each equality constraint has indicator (1 + σᵤσg)/2. Repeated expansion
and Griffiths give a comparison of unnormalised sums on the constrained
event, without estimating the probability of that event.
-/

namespace IsingCurrent
noncomputable section
open CurrentSwitch Finset

variable {E V : Type*} [DecidableEq V]

def pinned (g : V) (U : Finset V) (σ : Bits V) : Prop :=
  ∀ v ∈ U, σ v = σ g

theorem pinned_insert (g u : V) (U : Finset V) (σ : Bits V) :
    pinned g (insert u U) σ ↔ σ u = σ g ∧ pinned g U σ := by
  simp [pinned]

variable [Fintype E] [Fintype V] (G : Bonds E V) (J : E → ℝ) (g : V)

open scoped Classical in
def pinnedSum (U : Finset V) (A : Bits V) : ℝ :=
  ∑ σ, if pinned g U σ then spinWeight G J σ * character A σ else 0

theorem pinnedSum_empty (A : Bits V) :
    pinnedSum G J g ∅ A = spinSum G J A := by simp [pinnedSum, spinSum, pinned]

omit [Fintype V] [DecidableEq V] in
theorem sign_eq_iff (x y : Fin 2) : sign x = sign y ↔ x = y := by
  have h (z : Fin 2) : z = 0 ∨ z = 1 := by decide +revert
  rcases h x with rfl|rfl <;> rcases h y with rfl|rfl <;> norm_num

theorem pinnedSum_insert (u : V) (U : Finset V) (A : Bits V) :
    2 * pinnedSum G J g (insert u U) A =
      pinnedSum G J g U A + pinnedSum G J g U (A + pair u g) := by
  classical
  unfold pinnedSum
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hp : pinned g U σ
  · simp only [pinned_insert, hp, and_true, if_true, character_add, character_pair]
    have he := sign_eq_iff (σ u) (σ g)
    by_cases h : σ u = σ g
    · rw [if_pos h, h]
      rcases sign_cases (σ g) with hs|hs <;> rw [hs] <;> ring
    · rw [if_neg h]
      rcases sign_cases (σ u) with hu|hu <;> rcases sign_cases (σ g) with hg|hg
      all_goals first | exact (h (he.mp (hu.trans hg.symm))).elim | rw [hu, hg]; ring
  · simp [pinned_insert, hp]

theorem pinned_griffiths (A B : Bits V) (hJ : ∀ e, 0 ≤ J e) (U : Finset V) :
    correlation G J A * pinnedSum G J g U B ≤ pinnedSum G J g U (A+B) := by
  induction U using Finset.induction_on generalizing B with
  | empty =>
    rw [pinnedSum_empty, pinnedSum_empty, spinSum_eq_correlation, spinSum_eq_correlation, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (griffiths G J _ _ hJ) (spinPartition_pos _ _).le
  | @insert u U _ ih =>
    have h := add_le_add (ih B) (ih (B + pair u g))
    rw [← mul_add, ← pinnedSum_insert, ← add_assoc A B, ← pinnedSum_insert] at h
    linarith

theorem pinned_comparison (A : Bits V) (hJ : ∀ e, 0 ≤ J e) (U : Finset V) :
    correlation G J A * pinnedSum G J g U 0 ≤ pinnedSum G J g U A := by
  simpa only [add_zero] using pinned_griffiths G J g A 0 hJ U

end
end IsingCurrent
