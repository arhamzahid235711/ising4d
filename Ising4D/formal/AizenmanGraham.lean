import Ising4D.formal.FirstExit
import Ising4D.formal.Exposure

/-!
# The deleted-propagator inequality

The form of the Aizenman–Graham estimate in prop:ag retains two
correlations evaluated after deleting the same random component. The
proof integrates the deterministic first-exit estimate. An exact marked
exchange changes from the component carrying y,b to the one carrying
x,u. No source partition function is assumed positive.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V] [Fintype V]

/-- One oriented contribution, excluding the hyperbolic tangent. -/
def agArm (G : Bonds E V) (J : E → ℝ) (x a y b u v : V) : ℝ :=
  correlation G J (pair v a) *
    ∑ K : Set V, clusterMass G J x u K * remaining G J K y v * remaining G J K v b

/-- The interaction equals the average correlation loss on deleting the
component of the other pair, with its source correlation still included. -/
theorem interaction_loss (G : Bonds E V) (J : E → ℝ) (x a y b : V)
    (hJ : ∀ e, 0 ≤ J e) :
    interaction G J x a y b =
      ∑ C : Set V, clusterMass G J y b C *
        (correlation G J (pair x a) - remaining G J C x a) := by
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, clusterMass_sum _ _ _ _ hJ, ← disconnection_eq_sum _ _ _ _ _ _ hJ,
    interaction_swap]
  exact eq_sub_of_add_eq (interaction_add_disconnection _ _ _ _ _ _)

theorem ag_contact (G : Bonds E V) (J : E → ℝ) (x a y b : V) :
    (∑ C : Set V, clusterMass G J y b C *
      (if x ∈ C then correlation G J (pair x a) else 0)) =
      correlation G J (pair x a) * correlation G J (pair y x) * correlation G J (pair x b) := by
  rw [mul_assoc, ← clusterMass_visit, mul_sum]
  refine sum_congr rfl fun C _ => ?_
  by_cases h : x ∈ C <;> simp [h,mul_comm]

theorem ag_expose (G : Bonds E V) (J : E → ℝ) (x a y b u v : V) (hJ : ∀ e, 0 ≤ J e) :
    (∑ C : Set V, clusterMass G J y b C * exitCost G J C x a u v) =
    agArm G J x a y b u v := by
  rw [agArm, ← marked_exchange G J y b x u v hJ, mul_sum]
  refine sum_congr rfl fun C _ => ?_
  by_cases h : v ∈ C
  · simp only [exitCost, if_pos h]
    ac_rfl
  · simp [exitCost,h]

theorem ag_sum_expose (G : Bonds E V) (J : E → ℝ) (x a y b : V)
    (hJ : ∀ e, 0 ≤ J e) :
    (∑ C : Set V, clusterMass G J y b C *
      ∑ e, Real.tanh (J e) *
        (exitCost G J C x a (G.left e) (G.right e) +
         exitCost G J C x a (G.right e) (G.left e))) =
    ∑ e, Real.tanh (J e) *
      (agArm G J x a y b (G.left e) (G.right e) +
       agArm G J x a y b (G.right e) (G.left e)) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← ag_expose G J x a y b (G.left e) (G.right e) hJ,
    ← ag_expose G J x a y b (G.right e) (G.left e) hJ,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [← mul_add]
  ac_rfl

/-- Eq. (ag). The couplings are the nonnegative strengths in the
exponent. The sum uses each orientation of each bond once. -/
theorem aizenman_graham (G : Bonds E V) (J : E → ℝ) (x a y b : V)
    (hJ : ∀ e, 0 ≤ J e) :
    interaction G J x a y b ≤
      correlation G J (pair x a) * correlation G J (pair y x) * correlation G J (pair x b) +
      ∑ e, Real.tanh (J e) *
        (agArm G J x a y b (G.left e) (G.right e) +
         agArm G J x a y b (G.right e) (G.left e)) := by
  rw [interaction_loss _ _ _ _ _ _ hJ, ← ag_contact G J x a y b,
    ← ag_sum_expose G J x a y b hJ, ← sum_add_distrib]
  refine sum_le_sum fun C _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (first_exit G J C x a hJ)
    (clusterMass_nonneg G J y b C hJ)

/-- Drop just the deletion in the terminal propagator. The disconnection
factor is retained. -/
theorem agArm_le (G : Bonds E V) (J : E → ℝ) (x a y b u v : V) (hJ : ∀ e, 0 ≤ J e) :
    agArm G J x a y b u v ≤
      correlation G J (pair v a) * correlation G J (pair v b) * disconnection G J x u y v := by
  rw [agArm, mul_assoc, disconnection_eq_sum G J x u y v hJ, mul_comm (correlation G J (pair v b)),
    sum_mul]
  apply mul_le_mul_of_nonneg_left _ (correlation_nonneg G J _ hJ)
  refine sum_le_sum fun K _ => ?_
  exact mul_le_mul_of_nonneg_left (remaining_le G J K v b hJ)
    (mul_nonneg (clusterMass_nonneg G J x u K hJ) (remaining_nonneg G J K y v hJ))

/-- Weaker form following eq. (ag), still before the thermodynamic limit. -/
theorem aizenman_graham_weak (G : Bonds E V) (J : E → ℝ) (x a y b : V)
    (hJ : ∀ e, 0 ≤ J e) :
    interaction G J x a y b ≤
      correlation G J (pair x a) * correlation G J (pair y x) * correlation G J (pair x b) +
      ∑ e, Real.tanh (J e) *
        (correlation G J (pair (G.right e) a) * correlation G J (pair (G.right e) b) *
           disconnection G J x (G.left e) y (G.right e) +
         correlation G J (pair (G.left e) a) * correlation G J (pair (G.left e) b) *
           disconnection G J x (G.right e) y (G.left e)) := by
  refine (aizenman_graham G J x a y b hJ).trans (add_le_add le_rfl ?_)
  refine sum_le_sum fun e _ => ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (agArm_le _ _ _ _ _ _ _ _ hJ) (agArm_le _ _ _ _ _ _ _ _ hJ))
    (bond_tanh_nonneg _ (hJ e))

end
end IsingCurrent
