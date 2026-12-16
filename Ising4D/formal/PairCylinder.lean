import Ising4D.formal.Cylinder
import Ising4D.formal.Adaptive

/-!
# Joint finite-edge tests of two free lattice currents

The test is an arbitrary bounded function of both count vectors. Mixing
and projection estimates of individual edge counts are unnecessary. The
full second-current test is averaged first, retaining its dependence on
the first current, and changes with the volume.
-/

namespace IsingLattice.Cylinder

noncomputable section
open IsingCurrent CurrentSwitch Finset Filter
open scoped Topology Classical

variable {β : ℝ}

theorem finiteTest_bound (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site)
    (f : Counts H → ℝ) {M : ℝ} (hf : ∀ q, |f q| ≤ M) (S : Finset Site) :
    |finiteTest β H A f S| ≤ M := by
  let G := graph S
  let J := fun _ : bonds S => β
  let F := fun n => f (readCounts H S n)
  have hM := (abs_nonneg _).trans (hf 0)
  have hs := summable_real_norm (summable_observedRaw G J A F (fun n => hf (readCounts H S n)))
  have hp : 0 < Z G J 0 := Z_pos _ _ (fun _ => hβ)
  have h : ‖observedRaw G J A F‖ ≤ Z G J A * M := by
    refine le_trans (norm_tsum_le_tsum_norm hs) ?_
    rw [Z, ← tsum_mul_right]
    refine hs.tsum_le_tsum (fun n => ?_) ((summable_mass G J A).mul_right M)
    have hn := mass_nonneg G J A (fun _ => hβ) n
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hn,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf _) hn
  change |observedRaw G J A F / Z G J 0| ≤ M
  rw [abs_div,abs_of_pos hp,← Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right h hp.le).trans ?_
  rw [← div_mul_eq_mul_div]
  exact mul_le_of_le_one_left hM (finiteCorr_le_one S hβ A)

theorem varying_test_tendsto (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site)
    (f : Finset Site → Counts H → ℝ) (g : Counts H → ℝ)
    {M : ℝ} (hf : ∀ S q, |f S q| ≤ M)
    (ht : ∀ q, Tendsto (fun S => f S q) atTop (𝓝 (g q))) :
    Tendsto (fun S => finiteTest β H A (f S) S) atTop (𝓝 (test β H A g)) := by
  have h : Tendsto (fun S => ∑' q, finiteLaw β H A S q * f S q) atTop
      (𝓝 (test β H A g)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun S q => finiteLaw β H A S q * f S q)
      ((hasSum_weight (fun _ : H => β)).summable.mul_right M)
      (fun q => (finiteLaw_tendsto hβ H A q).mul (ht q))
      (Eventually.of_forall fun S q => ?_)
    have hq := finiteLaw_bounds hβ H A S q
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hq.1, Real.norm_eq_abs]
    exact mul_le_mul hq.2 (hf S q) (abs_nonneg _) (hq.1.trans hq.2)
  refine h.congr' ?_
  filter_upwards [eventually_window H] with S hs
  exact (finiteLaw_test hβ hs A (f S) (hf S)).tsum_eq

def finitePair (β : ℝ) (H : Finset Edge) (A B : Bits Site)
    (f : Counts H → Counts H → ℝ) (S : Finset Site) : ℝ :=
  pairW (graph S) (fun _ => β) (fun _ => β) A B
    (fun n m => f (readCounts H S n) (readCounts H S m))

def pairTest (β : ℝ) (H : Finset Edge) (A B : Bits Site)
    (f : Counts H → Counts H → ℝ) : ℝ :=
  test β H A (fun n => test β H B (f n))

theorem finitePair_tendsto (hβ : 0 ≤ β) (H : Finset Edge) (A B : Bits Site)
    (f : Counts H → Counts H → ℝ) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    Tendsto (finitePair β H A B f) atTop (𝓝 (pairTest β H A B f)) := by
  refine (varying_test_tendsto hβ H A
    (fun S q => finiteTest β H B (f q) S) (fun q => test β H B (f q))
    (fun S q => finiteTest_bound hβ H B (f q) (hf q) S)
    (fun q => finiteTest_tendsto hβ H B (f q) (hf q))).congr ?_
  intro S
  rw [finitePair,pairW_iterated _ _ _ _ _ _ (fun _ _ => hf _ _)]
  simp only [finiteTest,observe_eq_tsum]

theorem pairTest_project (hβ : 0 ≤ β) {H K : Finset Edge} (h : H ⊆ K)
    (A B : Bits Site) (f : Counts H → Counts H → ℝ) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    pairTest β K A B (fun n m => f (project h n) (project h m)) =
      pairTest β H A B f :=
  tendsto_nhds_unique
    (finitePair_tendsto hβ K A B _ (fun n m => hf (project h n) (project h m)))
    (finitePair_tendsto hβ H A B f hf)

theorem pairTest_summable (hβ : 0 ≤ β) (H : Finset Edge) (A B : Bits Site)
    (f : Counts H → Counts H → ℝ) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    Summable (fun p : Counts H × Counts H =>
      law β H A p.1 * law β H B p.2 * f p.1 p.2) := by
  have hp := hasSum_real_mul (law_summable hβ H A).hasSum (law_summable hβ H B).hasSum
  refine Summable.of_norm_bounded _ ((summable_real_norm hp.summable).mul_right M) ?_
  intro p
  rw [norm_mul, Real.norm_eq_abs (f p.1 p.2)]
  exact mul_le_mul_of_nonneg_left (hf _ _) (norm_nonneg _)

theorem pairTest_eq_tsum (hβ : 0 ≤ β) (H : Finset Edge) (A B : Bits Site)
    (f : Counts H → Counts H → ℝ) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    pairTest β H A B f =
      ∑' p : Counts H × Counts H, law β H A p.1 * law β H B p.2 * f p.1 p.2 := by
  rw [(pairTest_summable hβ H A B f hf).tsum_prod,pairTest,test]
  refine tsum_congr fun n => ?_
  rw [test, ← tsum_mul_left]
  exact tsum_congr fun _ => (mul_assoc _ _ _).symm

end
end IsingLattice.Cylinder
