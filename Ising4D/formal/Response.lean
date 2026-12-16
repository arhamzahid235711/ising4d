import Ising4D.formal.Spin
import Ising4D.formal.Cumulant
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-!
# Derivatives of finite spin correlations

The parameter can enter through each bond separately. At the point of
differentiation the coupling strengths must be nonnegative for the
disconnection formula. Their derivatives may have either sign.
Every endpoint weight in a tested sum is held fixed in the derivative.
The result is a finite-volume identity, before the infinite-volume
summation and the change of variable from inverse temperature to χ.
-/

namespace IsingCurrent
noncomputable section

open CurrentSwitch Finset

variable {E V : Type*} [Fintype E] [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
theorem energy_hasDerivAt (G : Bonds E V) (J : ℝ → E → ℝ) (d : E → ℝ)
    (β : ℝ) (h : ∀ e, HasDerivAt (fun t => J t e) (d e) β) (σ : Bits V) :
    HasDerivAt (fun t => energy G (J t) σ) (energy G d σ) β :=
  HasDerivAt.sum (u := univ) (A := fun e t =>
    J t e * (sign (σ (G.left e)) * sign (σ (G.right e))))
    (A' := fun e => d e * (sign (σ (G.left e)) * sign (σ (G.right e))))
    (fun e _ => (h e).mul_const _)

theorem spinSum_hasDerivAt (G : Bonds E V) (J : ℝ → E → ℝ) (d : E → ℝ)
    (β : ℝ) (h : ∀ e, HasDerivAt (fun t => J t e) (d e) β) (A : Bits V) :
    HasDerivAt (fun t => spinSum G (J t) A)
      (∑ e, d e * spinSum G (J β) (A + pair (G.left e) (G.right e))) β := by
  have hs := HasDerivAt.sum (u := univ)
    (A := fun σ t => spinWeight G (J t) σ * character A σ)
    (A' := fun σ => spinWeight G (J β) σ * energy G d σ * character A σ)
    (fun σ _ => (energy_hasDerivAt G J d β h σ).exp.mul_const _)
  refine hs.congr_deriv ?_
  simp only [spinSum, energy, character_add, character_pair, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun σ _ => ?_
  ring

theorem correlation_hasDerivAt (G : Bonds E V) (J : ℝ → E → ℝ) (d : E → ℝ)
    (β : ℝ) (h : ∀ e, HasDerivAt (fun t => J t e) (d e) β) (A : Bits V) :
    HasDerivAt (fun t => correlation G (J t) A)
      (∑ e, d e * (correlation G (J β) (A + pair (G.left e) (G.right e)) -
        correlation G (J β) A * correlation G (J β) (pair (G.left e) (G.right e)))) β := by
  have hn := spinSum_hasDerivAt G J d β h A
  have hd := spinSum_hasDerivAt G J d β h 0
  simp only [spinSum_zero, zero_add] at hd
  have hp := (spinPartition_pos G (J β)).ne'
  rw [show (fun t => correlation G (J t) A) =
       (fun t => spinSum G (J t) A / spinPartition G (J t)) from
       funext (fun t => correlation_eq_spinSum G (J t) A)]
  -- Replace the derivative of the quotient by the sum of spin covariances.
  refine (hn.div hd hp).congr_deriv ?_
  rw [div_eq_iff (pow_ne_zero 2 hp)]
  simp only [spinSum_eq_correlation, Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  ring

/-- The finite bond derivative, including changes to one bond alone. -/
theorem twoPoint_path_hasDerivAt (G : Bonds E V) (J : ℝ → E → ℝ) (d : E → ℝ)
    (x y : V) (β : ℝ) (h : ∀ e, HasDerivAt (fun t => J t e) (d e) β)
    (hβ : ∀ e, 0 ≤ J β e) :
    HasDerivAt (fun t => correlation G (J t) (pair x y))
      (∑ e, d e * (disconnection G (J β) (G.left e) x (G.right e) y +
        disconnection G (J β) (G.left e) y (G.right e) x)) β := by
  refine (correlation_hasDerivAt G J d β h (pair x y)).congr_deriv ?_
  exact sum_congr rfl fun e _ =>
    congrArg (d e * ·) (bond_rule G (J β) x y (G.left e) (G.right e) hβ)

/-- Scale the full coupling profile by β. The two assignments are both
present since the edge index counts each unoriented bond only once. -/
theorem twoPoint_hasDerivAt (G : Bonds E V) (J : E → ℝ) (x y : V) (β : ℝ)
    (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e) :
    HasDerivAt (fun t : ℝ => correlation G (fun e => t * J e) (pair x y))
      (∑ e, J e * (disconnection G (fun f => β * J f) (G.left e) x (G.right e) y +
        disconnection G (fun f => β * J f) (G.left e) y (G.right e) x)) β := by
  apply twoPoint_path_hasDerivAt G (fun t e => t * J e) J x y β
  · intro e
    simpa only [one_mul] using (hasDerivAt_id' β).mul_const (J e)
  · exact fun e => mul_nonneg hβ (hJ e)

/-- Sum with an arbitrary test of the ordered endpoints. Both orientations
now use the same disconnection mass and the test records the assignment. -/
theorem testedPairs_hasDerivAt (G : Bonds E V) (J : E → ℝ) (φ : V → V → ℝ)
    (β : ℝ) (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e) :
    HasDerivAt (fun t : ℝ => ∑ x, ∑ y,
        φ x y * correlation G (fun e => t * J e) (pair x y))
      (∑ e, J e * ∑ x, ∑ y, (φ x y + φ y x) *
        disconnection G (fun f => β * J f) (G.left e) x (G.right e) y) β := by
  let M := fun e x y => disconnection G (fun f => β * J f) (G.left e) x (G.right e) y
  have ht (x y : V) : HasDerivAt
      (fun t : ℝ => φ x y * correlation G (fun e => t * J e) (pair x y))
      (φ x y * ∑ e, J e * (M e x y + M e y x)) β :=
    (twoPoint_hasDerivAt G J x y β hβ hJ).const_mul _
  have hs := HasDerivAt.sum (u := (univ : Finset V)) (fun x _ =>
    HasDerivAt.sum (u := (univ : Finset V)) (fun y _ => ht x y))
  have reorder (A : V → V → E → ℝ) :
      (∑ x, ∑ y, ∑ e, A x y e) = ∑ e, ∑ x, ∑ y, A x y e :=
    calc
      _ = ∑ x, ∑ e, ∑ y, A x y e := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  have orient (e : E) : (∑ x, ∑ y, φ x y * (M e x y + M e y x)) =
      ∑ x, ∑ y, (φ x y + φ y x) * M e x y := by
    simp only [mul_add, add_mul, sum_add_distrib]
    exact congrArg (_ + ·) sum_comm
  refine hs.congr_deriv ?_
  calc
    _ = ∑ x, ∑ y, ∑ e, J e * (φ x y * (M e x y + M e y x)) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = ∑ e, J e * ∑ x, ∑ y, φ x y * (M e x y + M e y x) := by
      rw [reorder]
      simp only [Finset.mul_sum]
    _ = _ := sum_congr rfl fun e _ => congrArg (J e * ·) (orient e)

end
end IsingCurrent
