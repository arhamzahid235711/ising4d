import Ising4D.formal.NeutralRate
import Ising4D.formal.Stray

/-!
# The normalized version of the neutral crossing estimate

The raw comparison retains both source masses until the last step.
Here the source partition functions must actually be positive. The
expectation is specified through a convergent series, so a nonsummable
test cannot produce a default zero value.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]

theorem bounded_pair_expectation (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (F : Counts E → Counts E → ℝ) {M : ℝ} (hF : ∀ n m, |F n m| ≤ M) :
    HasSum (fun p : Counts E × Counts E => prob G J A p.1 * prob G K B p.2 * F p.1 p.2)
      (pairRaw G J K A B F / (Z G J A * Z G K B)) := by
  refine ((summable_pairTerm G J A K B F hF).hasSum.div_const _).congr_fun fun p => ?_
  rw [prob, prob, div_mul_div_comm, div_mul_eq_mul_div, pairTerm]

/-- The two separately normalized currents form a probability. -/
theorem product_probability (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (hA : 0 < Z G J A) (hB : 0 < Z G K B) :
    (∀ n m, 0 ≤ prob G J A n * prob G K B m) ∧
      HasSum (fun p : Counts E × Counts E => prob G J A p.1 * prob G K B p.2) 1 := by
  constructor
  · intro n m
    exact mul_nonneg (div_nonneg (mass_nonneg G J A hJ _) hA.le)
      (div_nonneg (mass_nonneg G K B hK _) hB.le)
  · have h := bounded_pair_expectation G J K A B (fun _ _ => 1) (fun _ _ => le_of_eq abs_one)
    simpa only [mul_one, pairRaw_one, div_self (mul_pos hA hB).ne'] using h

/-- A bound of mass times C gives an expectation bound with the same C. -/
theorem pair_expectation_le (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (F : Counts E → Counts E → ℝ) {M C : ℝ} (hF : ∀ n m, |F n m| ≤ M)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (hA : 0 < Z G J A) (hB : 0 < Z G K B)
    (h : pairW G J K A B F ≤ correlation G J A * correlation G K B * C) :
    ∃ r : ℝ,
      HasSum (fun p : Counts E × Counts E => prob G J A p.1 * prob G K B p.2 * F p.1 p.2) r ∧
      r ≤ C := by
  refine ⟨_, bounded_pair_expectation G J K A B F hF, ?_⟩
  rw [pairW, correlation, correlation, div_mul_div_comm, div_mul_eq_mul_div] at h
  have hp := mul_pos (Z_pos G J hJ) (Z_pos G K hK)
  rw [div_le_iff₀ (mul_pos hA hB), mul_comm C]
  exact (div_le_div_iff_of_pos_right hp).mp h

open IsingLattice

/-- The probability expectation in Lemma (neutral), with explicit
homogeneous spin inputs. Independent of all finite-volume source
partition functions as long as the indicated laws exist. -/
theorem uniform_neutral_expectation {β A B C c : ℝ}
    (h : SharpEnvelope β A B c) (hIR : InfraredMajorant β C) (hC : 0 ≤ C) :
    ∃ m₀ : ℕ, ∀ m M : ℕ, m₀ ≤ m → 32*m ≤ M →
      ∀ (S : Finset Site) (j k : bonds S → ℝ),
        (∀ e, 0 ≤ j e) → (∀ e, j e ≤ β) → (∀ e, 0 ≤ k e) → (∀ e, k e ≤ β) →
        (∀ e, ¬ Detector.belt (spinGraph S) (spinRadius S) m M e → j e = k e) →
      ∀ a x b y : S, 0 < Z (spinGraph S) j (pair a x) → 0 < Z (spinGraph S) k (pair b y) →
      ∃ r : ℝ, HasSum (fun p : Counts (bonds S) × Counts (bonds S) =>
        prob (spinGraph S) j (pair a x) p.1 * prob (spinGraph S) k (pair b y) p.2 *
        neutralCount (spinGraph S) (Detector.belt (spinGraph S) (spinRadius S) m M)
          (MeetsBoth (heightLevel (spinRadius S) (2*m)) (heightLevel (spinRadius S) (M/2)))
          a x b y p.1 p.2) r ∧
        r ≤ neutralFactor B C * ((m : ℝ)^2 * crossingLog m * crossingLog M / (M : ℝ)^2) := by
  obtain ⟨m₀,hm₀⟩ := uniform_neutral_crossings h hIR hC
  refine ⟨m₀, ?_⟩
  intro m M hm hgap S j k hj hub hk hvk hjk a x b y hax hby
  exact pair_expectation_le (spinGraph S) j k (pair a x) (pair b y) _
    (neutralCount_bound _ _ _ _ _ _ _) hj hk hax hby
    (hm₀ m M hm hgap S j k hj hub hk hvk hjk a x b y)

end
end IsingCurrent
