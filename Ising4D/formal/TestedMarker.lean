import Ising4D.formal.MarkerPrice
import Ising4D.formal.GapInsertion

/-!
# Replacing the raw marker in one tested integral

The same indicator restriction on the terminal is kept in both
integrals. The test is bounded, signed, and may read the entire first
current and terminal jointly. A second step will impose the two
spatial restrictions needed for insertion.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]

theorem pairW_contrast (G : Bonds E V) (J L : E → ℝ) (A B : Bits V)
    (F H T : Counts E → Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hL : ∀ e, 0 ≤ L e)
    {x y z : ℝ} (hF : ∀ n k, |F n k| ≤ x) (hH : ∀ n k, |H n k| ≤ y)
    (hT : ∀ n k, |T n k| ≤ z) (h : ∀ n k, |F n k - H n k| ≤ T n k) :
    |pairW G J L A B F - pairW G J L A B H| ≤ pairW G J L A B T := by
  rw [pairW_observe _ _ _ _ _ _ hF,pairW_observe _ _ _ _ _ _ hH,pairW_observe _ _ _ _ _ _ hT]
  rw [← observe_sub G J A _ _ (fun n => observe_abs_le G L B hL (hF n))
    (fun n => observe_abs_le G L B hL (hH n))]
  apply observe_abs_mono _ _ _ hJ (fun n => observe_abs_le G L B hL (hT n))
  intro n
  rw [← observe_sub G L B _ _ (hF n) (hH n)]
  exact observe_abs_mono _ _ _ hL (hT n) (h n)

theorem markerError_test (G : Bonds E V) (J : E → ℝ) (a y : V) (d : V → ℕ)
    (l M : ℕ) (P : Finset V) (w : V → ℝ) (K : ℝ) (Ψ : Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z ∈ P, 0 ≤ w z) (hK : 0 ≤ K)
    {Z : ℝ} (hΨ : ∀ n, |Ψ n| ≤ Z) :
    |pairW G J J (pair a y) 0 (fun n k => cappedMarker G d l M P w K (n+k) * Ψ n) -
      pairW G J J (pair a y) 0 (fun n k => rawMarker G a P w (n+k) * Ψ n)| ≤
      markerError G J a y d l M P w K * Z := by
  let A := ∑ z ∈ P, w z
  have hc (N) : |cappedMarker G d l M P w K N| ≤ K := by
    obtain ⟨hu,hv⟩ := cappedMarker_bounds G d l M P w K hw hK N
    rwa [abs_of_nonneg hu]
  rw [markerError,← pairW_mul_const]
  apply pairW_contrast _ _ _ _ _ _ _ _ hJ hJ (x := K*Z) (y := A*Z) (z := (A+K)*|Z|)
  · intro n k
    rw [abs_mul]
    exact mul_le_mul (hc _) (hΨ n) (abs_nonneg _) hK
  · intro n k
    rw [abs_mul]
    exact mul_le_mul (rawMarker_abs G a P w hw _) (hΨ n) (abs_nonneg _) (sum_nonneg hw)
  · intro n k
    rw [abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (rawMarker_abs G a P w hw _) (hc _))) (abs_nonneg _)
  · intro n k
    rw [← sub_mul,abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hΨ n) (abs_nonneg _)

/-- Exchange the finite sum over marks with the infinitely many count
pairs. Each bound is taken before summing in z. -/
theorem rawMarker_test (G : Bonds E V) (J : E → ℝ) (a y : V)
    (P : Finset V) (w : V → ℝ) (Ψ : Counts E → ℝ)
    {Z : ℝ} (hΨ : ∀ n, |Ψ n| ≤ Z) :
    pairW G J J (pair a y) 0 (fun n k => rawMarker G a P w (n+k) * Ψ n) =
      ∑ z ∈ P, w z * visitIntegral G J a y z (fun _ n _ => Ψ n) := by
  let F := fun z n k => (w z * if Joined G (n+k) a z then 1 else 0) * Ψ n
  have hf (z) (_ : z ∈ P) : ∃ U, ∀ n k, |F z n k| ≤ U := by
    refine ⟨|w z| * Z,fun n k => ?_⟩
    unfold F
    rw [abs_mul]
    apply mul_le_mul _ (hΨ n) (abs_nonneg _) (abs_nonneg _)
    split <;> simp
  simp only [rawMarker,sum_mul]
  rw [pairW_finset_sum G J J _ _ P F hf]
  apply sum_congr rfl
  intro z _
  rw [visitIntegral,mul_comm,← pairW_mul_const]
  apply pairW_congr_sources
  intro n k _ _
  unfold F onTotal
  split <;> simp [mul_comm]

variable [Fintype V]

def testedMarker (G : Bonds E V) (J : E → ℝ) (X : Set V) (a : V)
    (h : V → ℝ) (d : V → ℕ) (l M : ℕ) (P : Finset V) (w : V → ℝ)
    (K : ℝ) (Ψ : V → Counts E → ℝ) : ℝ :=
  ∑ y, terminalWeight h X a y * pairW G J J (pair a y) 0
    (fun n k => cappedMarker G d l M P w K (n+k) * Ψ y n)

/-- A signed test bounded by Z costs exactly the discrepancy budget
times Z. There is no dependence on a decomposition into product tests. -/
theorem testedMarker_error (G : Bonds E V) (J : E → ℝ) (X : Set V) (a : V)
    (h : V → ℝ) (d : V → ℕ) (l M : ℕ) (P : Finset V) (w : V → ℝ)
    (K : ℝ) (Ψ : V → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ y, 0 ≤ h y) (hw : ∀ z ∈ P, 0 ≤ w z)
    (hK : 0 ≤ K) {Z : ℝ} (hΨ : ∀ y n, |Ψ y n| ≤ Z) :
    |testedMarker G J X a h d l M P w K Ψ -
      ∑ z ∈ P, w z * terminalVisit G J X a z h (fun y _ n _ => Ψ y n)| ≤
      Z * markerDeviation G J X a h d l M P w K := by
  rw [testedMarker,markerDeviation,mul_comm Z,sum_mul]
  simp only [terminalVisit,mul_sum]
  rw [sum_comm (s := P),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  have he : (∑ z ∈ P, w z * (terminalWeight h X a y *
        visitIntegral G J a y z (fun _ n _ => Ψ y n))) =
      terminalWeight h X a y *
        pairW G J J (pair a y) 0 (fun n k => rawMarker G a P w (n+k) * Ψ y n) := by
    rw [rawMarker_test _ _ _ _ _ _ _ (hΨ y),mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,← mul_sub,abs_mul,abs_of_nonneg (terminalWeight_nonneg hh X a y),mul_assoc]
  exact mul_le_mul_of_nonneg_left (markerError_test G J a y d l M P w K (Ψ y)
    hJ hw hK (hΨ y)) (terminalWeight_nonneg hh _ _ _)

end
end IsingCurrent
