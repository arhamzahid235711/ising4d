import Ising4D.formal.LocalMarker

/-!
# Integrating the localisation error

The costs of the cap and the two directions of misclassification are
kept separate. A single supplementary law is used throughout. These
finite inequalities require no lower bound on a source correlation.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset IsingLattice
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

/-- The single-terminal absolute deviation. -/
def markerError (G : Bonds E V) (J : E → ℝ) (a y : V) (d : V → ℕ)
    (l M : ℕ) (P : Finset V) (w : V → ℝ) (K : ℝ) : ℝ :=
  pairW G J J (pair a y) 0 (fun n k =>
    |rawMarker G a P w (n+k) - cappedMarker G d l M P w K (n+k)|)

omit [Fintype V] in
/-- The integral of the cap price, the missed visits and a single
spurious-visit price per band. This identity handles the weights of
the three charges before any spatial bound. -/
theorem markerCharges (G : Bonds E V) (J : E → ℝ) (a y : V) (d : V → ℕ)
    (l M r : ℕ) (P : Finset V) (w : V → ℝ) (K : ℝ) (p : ℕ)
    (hw : ∀ z ∈ P, 0 ≤ w z) (hK : 0 < K) :
    pairW G J J (pair a y) 0 (fun n k =>
      rawMarker G a P w (n+k) ^ (p+1) / K^p +
      (∑ z ∈ P, w z * if MissedVisit G d l M a z (n+k) then 1 else 0) +
      (if Bypass G d l r a (n+k) then K else 0)) =
    pairW G J J (pair a y) 0 (fun n k => rawMarker G a P w (n+k) ^ (p+1)) / K^p +
      (∑ z ∈ P, w z * eventMass G J (pair a y) 0 (MissedVisit G d l M a z)) +
      K * eventMass G J (pair a y) 0 (Bypass G d l r a) := by
  let A := fun n k => rawMarker G a P w (n+k) ^ (p+1) / K^p
  let B := fun z n k => w z * if MissedVisit G d l M a z (n+k) then 1 else 0
  let C := fun n k => if Bypass G d l r a (n+k) then K else 0
  let T := ∑ z ∈ P, w z
  have ha (n k) : |A n k| ≤ T^(p+1) / K^p := by
    unfold A
    rw [abs_div, abs_pow,abs_of_pos (pow_pos hK p)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (rawMarker_abs G a P w hw _) _) (pow_pos hK _).le
  have hb (z : V) (hz : z ∈ P) (n k) : |B z n k| ≤ w z := by
    unfold B
    split <;> simp [abs_of_nonneg (hw z hz),hw z hz]
  have hB (n k) : |∑ z ∈ P, B z n k| ≤ T :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => hb z hz n k)
  have hc (n k) : |C n k| ≤ K := by
    unfold C
    split <;> simp [abs_of_pos hK,hK.le]
  have hab (n k) : |A n k + ∑ z ∈ P, B z n k| ≤ T^(p+1) / K^p + T :=
    (abs_add_le _ _).trans (add_le_add (ha n k) (hB n k))
  rw [pairW_add _ _ _ _ _ _ _ hab hc,pairW_add _ _ _ _ _ _ _ ha hB,
    pairW_finset_sum _ _ _ _ _ P B (fun z hz => ⟨w z,hb z hz⟩)]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · unfold A
      simp only [div_eq_mul_inv,pairW_mul_const]
    · apply sum_congr rfl
      intro z _
      rw [mul_comm,eventMass,← pairW_mul_const]
      apply pairW_congr_sources
      intro n k _ _
      unfold B onTotal
      split <;> simp
  · rw [mul_comm,eventMass,← pairW_mul_const]
    apply pairW_congr_sources
    intro n k _ _
    unfold C onTotal
    split <;> simp

/-- With the first switch already paid, each missed visit costs at most
the short exit times the long continuation mass. -/
theorem markerError_le (G : Bonds E V) (J : E → ℝ) (a y : V) (d : V → ℕ)
    (l M r : ℕ) (P : Finset V) (w : V → ℝ) (K : ℝ) (p : ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hd : Detector.Height G d) (ha : d a ≤ l)
    (hl : l ≤ r) (hr : ∀ z ∈ P, r ≤ d z)
    (hw : ∀ z ∈ P, 0 ≤ w z) (hK : 0 < K) :
    markerError G J a y d l M P w K ≤
    pairW G J J (pair a y) 0 (fun n k => rawMarker G a P w (n+k) ^ (p+1)) / K^p +
      (∑ z ∈ P, w z * (singleHit G J {v | M < d v} a z * correlation G J (pair z y))) +
      K * eventMass G J (pair a y) 0 (Bypass G d l r a) := by
  apply le_trans _ (add_le_add (add_le_add (le_refl _) (sum_le_sum fun z hz =>
    mul_le_mul_of_nonneg_left (missed_mass G d hd l M J a z y hJ ha (hl.trans (hr z hz)))
      (hw z hz))) (le_refl _))
  rw [← markerCharges _ _ _ _ _ _ _ _ _ _ _ _ hw hK]
  let T := ∑ z ∈ P, w z
  apply pairW_mono _ _ _ _ _ hJ hJ (L := T+K) (R := T^(p+1) / K^p + T + K)
  · intro n k
    rw [abs_abs]
    obtain ⟨h1,h2⟩ := cappedMarker_bounds G d l M P w K hw hK.le (n+k)
    exact (abs_sub _ _).trans (add_le_add (rawMarker_abs G a P w hw _)
      ((abs_of_nonneg h1).trans_le h2))
  · intro n k
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_div,abs_pow,abs_of_pos (pow_pos hK p)]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
          (rawMarker_abs G a P w hw _) _) (pow_pos hK _).le
      · apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro z hz
        split <;> simp [abs_of_nonneg (hw z hz),hw z hz]
    · split <;> simp [abs_of_pos hK,hK.le]
  · intro n k _ _
    exact marker_discrepancy G d l M r a P w K p hw hK hr (n+k)

/-- Sum the discrepancy over endpoints, keeping the original mask and
denominator on the current from a. -/
def markerDeviation (G : Bonds E V) (J : E → ℝ) (X : Set V) (a : V)
    (h : V → ℝ) (d : V → ℕ) (l M : ℕ) (P : Finset V) (w : V → ℝ) (K : ℝ) : ℝ :=
  ∑ y, terminalWeight h X a y * markerError G J a y d l M P w K

/-- Integrated localization cost. The exit cost E is absolute for
the short pair. The bypass cost B is relative to the original row,
including its mask. Neither row is divided out. -/
theorem markerDeviation_le (G : Bonds E V) (J : E → ℝ) (X : Set V) (a : V)
    (h : V → ℝ) (d : V → ℕ) (l M r : ℕ) (P : Finset V) (w : V → ℝ) (K : ℝ) (p : ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hd : Detector.Height G d) (ha : d a ≤ l)
    (hl : l ≤ r) (hr : ∀ z ∈ P, r ≤ d z)
    (hh : ∀ y, 0 ≤ h y) (hw : ∀ z ∈ P, 0 ≤ w z) (hK : 0 < K)
    {E₀ B F : ℝ} (he : 0 ≤ E₀)
    (hexit : ∀ z ∈ P, singleHit G J {v | M < d v} a z ≤ E₀)
    (hbypass : ∀ y, eventMass G J (pair a y) 0 (Bypass G d l r a) ≤
      correlation G J (pair a y) * B)
    (hrow : ∀ z ∈ P, terminalRow G J ∅ z h ≤ F) :
    markerDeviation G J X a h d l M P w K ≤
      markerMoment G J X a h P w (p+1) / K^p +
      (∑ z ∈ P, w z) * E₀ * F +
      K * (terminalRow G J X a h * B) := by
  have h1 := sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left
    (markerError_le G J a y d l M r P w K p hJ hd ha hl hr hw hK)
    (terminalWeight_nonneg hh X a y))
  apply h1.trans
  simp only [mul_add,sum_add_distrib]
  apply add_le_add
  · apply add_le_add
    · simp [markerMoment,div_eq_mul_inv,sum_mul,mul_assoc]
    · simp only [mul_sum]
      rw [sum_comm,sum_mul,sum_mul]
      apply sum_le_sum
      intro z hz
      apply le_trans _ (mul_le_mul_of_nonneg_left (hrow z hz) (mul_nonneg (hw z hz) he))
      rw [terminalRow_eq_sum,mul_sum]
      apply sum_le_sum
      intro y _
      have hx : terminalWeight h X a y ≤ terminalWeight h ∅ a y :=
        terminalWeight_antitone hh a y (Set.empty_subset X)
      have hcorr := correlation_nonneg G J (pair z y) hJ
      apply le_trans (mul_le_mul hx
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hexit z hz) hcorr) (hw z hz))
        (mul_nonneg (hw z hz) (mul_nonneg (singleHit_nonneg _ _ _ _ _ hJ) hcorr))
        (terminalWeight_nonneg hh ∅ a y))
      rw [show terminalWeight h ∅ a y = terminalWeight h ∅ z y by simp [terminalWeight]]
      exact le_of_eq (by ring)
  · rw [terminalRow_eq_sum,sum_mul,mul_sum]
    apply sum_le_sum
    intro y _
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hbypass y) hK.le)
      (terminalWeight_nonneg hh X a y))
    exact le_of_eq (by ring)

end
end IsingCurrent
