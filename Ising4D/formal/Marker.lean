import Ising4D.formal.Cluster
import Ising4D.formal.Terminal

/-!
# Weighted marks in one supplemented source component

There is a single supplement, also in higher powers. The functions
here use the original source measure with its vacuum denominator,
and a nonnegative endpoint weight with the full-lattice normalization.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- Use w = 1/s on a band P to recover the raw marker V_i. -/
def rawMarker (G : Bonds E V) (a : V) (P : Finset V) (w : V → ℝ) (N : Counts E) : ℝ :=
  ∑ z ∈ P, w z * if Joined G N a z then 1 else 0

theorem rawMarker_bounds (G : Bonds E V) (a : V) (P : Finset V) (w : V → ℝ)
    (hw : ∀ z ∈ P, 0 ≤ w z) (N : Counts E) :
    0 ≤ rawMarker G a P w N ∧ rawMarker G a P w N ≤ ∑ z ∈ P, w z := by
  constructor
  · apply sum_nonneg
    intro z hz
    split <;> simp [hw z hz]
  · apply sum_le_sum
    intro z hz
    split <;> simp [hw z hz]

theorem rawMarker_abs (G : Bonds E V) (a : V) (P : Finset V) (w : V → ℝ)
    (hw : ∀ z ∈ P, 0 ≤ w z) (N : Counts E) :
    |rawMarker G a P w N| ≤ ∑ z ∈ P, w z := by
  obtain ⟨hl,hu⟩ := rawMarker_bounds G a P w hw N
  rwa [abs_of_nonneg hl]

variable [Fintype E] [Fintype V] [DecidableEq V]

/-- Tested mass, with an arbitrary real function of the finite root
component. No separate boundedness hypothesis is needed on the powerset. -/
theorem clusterMass_function (G : Bonds E V) (J : E → ℝ) (a y : V) (f : Set V → ℝ) :
    pairW G J J (pair a y) 0 (fun n k => f (cluster G (n+k) a)) =
      ∑ K : Set V, clusterMass G J a y K * f K := by
  have h := pairW_by_selection G J J (pair a y) 0 (fun n k => cluster G (n+k) a)
    (fun _ _ => 1) (fun K _ _ => f K) (fun _ _ => le_of_eq abs_one)
    (fun K => ⟨|f K|,fun _ _ => le_rfl⟩)
  simp only [one_mul] at h
  apply h.trans
  apply sum_congr rfl
  intro K _
  rw [pairW_mul_const]
  rfl

/-- The terminal mask X excludes deleted labels. Repetition of marks
in the p-th power is allowed and no independent copies are introduced. -/
def markerMoment (G : Bonds E V) (J : E → ℝ) (X : Set V) (a : V)
    (h : V → ℝ) (P : Finset V) (w : V → ℝ) (p : ℕ) : ℝ :=
  ∑ y, terminalWeight h X a y * pairW G J J (pair a y) 0
    (fun n k => rawMarker G a P w (n+k) ^ p)

theorem markerMoment_eq (G : Bonds E V) (J : E → ℝ) (X : Set V) (a : V)
    (h : V → ℝ) (P : Finset V) (w : V → ℝ) (p : ℕ) :
    markerMoment G J X a h P w p =
      ∑ y, terminalWeight h X a y *
        ∑ K : Set V, clusterMass G J a y K *
          (∑ z ∈ P, w z * if z ∈ K then 1 else 0) ^ p := by
  apply sum_congr rfl
  intro y _
  apply congrArg (terminalWeight h X a y * ·)
  exact clusterMass_function G J a y (fun K => (∑ z ∈ P, w z * if z ∈ K then 1 else 0) ^ p)

theorem markerMoment_zero (G : Bonds E V) (J : E → ℝ) (X : Set V) (a : V)
    (h : V → ℝ) (P : Finset V) (w : V → ℝ) (hJ : ∀ e, 0 ≤ J e) :
    markerMoment G J X a h P w 0 = terminalRow G J X a h := by
  simp only [markerMoment_eq,pow_zero,mul_one,clusterMass_sum _ _ _ _ hJ,terminalRow_eq_sum]

theorem markerMoment_nonneg (G : Bonds E V) (J : E → ℝ) (X : Set V) (a : V)
    (h : V → ℝ) (P : Finset V) (w : V → ℝ) (p : ℕ) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ y, 0 ≤ h y) (hw : ∀ z ∈ P, 0 ≤ w z) :
    0 ≤ markerMoment G J X a h P w p := by
  rw [markerMoment_eq]
  apply sum_nonneg
  intro y _
  apply mul_nonneg (terminalWeight_nonneg hh _ _ _)
  apply sum_nonneg
  intro K _
  apply mul_nonneg (clusterMass_nonneg _ _ _ _ _ hJ)
  apply pow_nonneg
  apply sum_nonneg
  intro z hz
  split <;> simp [hw z hz]

theorem markerMoment_one (G : Bonds E V) (J : E → ℝ) (X : Set V) (a : V)
    (h : V → ℝ) (P : Finset V) (w : V → ℝ) :
    markerMoment G J X a h P w 1 =
      ∑ z ∈ P, w z * correlation G J (pair a z) *
        ∑ y, terminalWeight h X a y * correlation G J (pair z y) := by
  rw [markerMoment_eq]
  simp only [mul_sum,pow_one]
  rw [sum_comm (s := P)]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have he := clusterMass_visit G J a y z
  rw [show w z * correlation G J (pair a z) *
      (terminalWeight h X a y * correlation G J (pair z y)) =
    w z * terminalWeight h X a y * (correlation G J (pair a z) * correlation G J (pair z y))
      by ring, ← he, mul_sum]
  apply sum_congr rfl
  intro K _
  split <;> ring

end
end IsingCurrent
