import Ising4D.formal.CurrentLimit

/-!
# Free lattice currents on cylinder tests

Identify each countable window mass with the actual finite current
projection once the window is present. Its limit has total mass equal
to the free spin correlation. For nested windows the masses agree under
projection. Total variation uses absolute summability on the full count
space of a fixed window.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch Finset Filter
open scoped Topology Classical

variable {S : Finset Site} {H K : Finset Edge} {β : ℝ}

def readCounts (H : Finset Edge) (S : Finset Site) (n : Counts (bonds S)) : Counts H :=
  fun e => pad (label S) n e.val

theorem readCounts_eq (h : H ⊆ window S) (n : Counts (bonds S)) :
    readCounts H S n = n ∘ (embedding h).edges := by
  funext e
  exact pad_image (label S) n ((embedding h).edges e)

theorem boundary_embedding (h : H ⊆ window S) (q : Counts H) :
    (graph S).boundary (pad (embedding h).edges q) = (windowGraph H).boundary q := by
  rw [(embedding h).boundary_pad]
  funext x
  exact pad_image (embedding h).vertices _ x

/-- Before division by the full normaliser, the exact denominator used
to turn the exterior partition function into a correlation is the
sourceless partition function of the exterior. -/
theorem finiteNumerator_test (β : ℝ) (h : H ⊆ window S) (A : Bits Site)
    (f : Counts H → ℝ) {M : ℝ} (hf : ∀ q, |f q| ≤ M) :
    HasSum (fun q => finiteNumerator β H A S q * f q)
      (observedRaw (graph S) (fun _ => β) A (fun n => f (readCounts H S n)) /
        Z (graph S) (strengths β H S) 0) := by
  have ht := (Restriction.observedRaw_restrict (graph S) (fun _ => β) A
    (embedding h).edges f hf).div_const (Z (graph S) (strengths β H S) 0)
  rw [strengths_eq β h] at ht
  simp_rw [readCounts_eq h]
  refine ht.congr_fun fun q => ?_
  rw [finiteNumerator, finiteReduced, correlation, boundary_embedding h, ← mul_div_assoc,
    div_mul_eq_mul_div]
  rfl

theorem finiteDen_eq (β : ℝ) (h : H ⊆ window S) :
    finiteDen β H S = Z (graph S) (fun _ => β) 0 / Z (graph S) (strengths β H S) 0 := by
  simpa only [observedRaw_one,mul_one,finiteDen] using
    (finiteNumerator_test β h 0 (fun _ => 1) (fun _ => le_of_eq abs_one)).tsum_eq

def finiteTest (β : ℝ) (H : Finset Edge) (A : Bits Site)
    (f : Counts H → ℝ) (S : Finset Site) : ℝ :=
  observe (graph S) (fun _ => β) A (fun n => f (readCounts H S n))

def test (β : ℝ) (H : Finset Edge) (A : Bits Site) (f : Counts H → ℝ) : ℝ :=
  ∑' q, law β H A q * f q

theorem finiteLaw_test (hβ : 0 ≤ β) (h : H ⊆ window S) (A : Bits Site)
    (f : Counts H → ℝ) {M : ℝ} (hf : ∀ q, |f q| ≤ M) :
    HasSum (fun q => finiteLaw β H A S q * f q) (finiteTest β H A f S) := by
  have ht := (finiteNumerator_test β h A f hf).div_const (finiteDen β H S)
  have he : observedRaw (graph S) (fun _ => β) A (fun n => f (readCounts H S n)) /
        Z (graph S) (strengths β H S) 0 / finiteDen β H S = finiteTest β H A f S := by
    rw [finiteDen_eq β h, div_div_div_cancel_right₀ (Z_pos _ _ (strengths_nonneg hβ H S)).ne']
    rfl
  rw [he] at ht
  exact ht.congr_fun fun q => div_mul_eq_mul_div _ _ _

theorem law_test_summable (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site)
    (f : Counts H → ℝ) {M : ℝ} (hf : ∀ q, |f q| ≤ M) :
    Summable (fun q => law β H A q * f q) := by
  refine Summable.of_norm_bounded _ ((law_summable hβ H A).mul_right M) (fun q => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (law_bounds hβ H A q).1, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf q) (law_bounds hβ H A q).1

theorem finiteTest_tendsto (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site)
    (f : Counts H → ℝ) {M : ℝ} (hf : ∀ q, |f q| ≤ M) :
    Tendsto (finiteTest β H A f) atTop (𝓝 (test β H A f)) := by
  have ht : Tendsto (fun S => ∑' q, finiteLaw β H A S q * f q) atTop
      (𝓝 (test β H A f)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun S q => finiteLaw β H A S q * f q)
      ((hasSum_weight (fun _ : H => β)).summable.mul_right M)
      (fun q => (finiteLaw_tendsto hβ H A q).mul_const (f q))
      (Eventually.of_forall fun S q => ?_)
    have hq := finiteLaw_bounds hβ H A S q
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hq.1, Real.norm_eq_abs]
    exact mul_le_mul hq.2 (hf q) (abs_nonneg _) (hq.1.trans hq.2)
  refine ht.congr' ?_
  filter_upwards [eventually_window H] with S h
  exact (finiteLaw_test hβ h A f hf).tsum_eq

theorem law_total (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) :
    ∑' q, law β H A q = freeCorr β A := by
  have ht := finiteTest_tendsto hβ H A (fun _ => 1) (fun _ => le_of_eq abs_one)
  rw [show finiteTest β H A (fun _ => 1) = (fun S => finiteCorr S β A) from
    funext fun S => observe_one _ _ _] at ht
  simp only [test,mul_one] at ht
  exact tendsto_nhds_unique ht (finiteCorr_tendsto hβ A)

def project (h : H ⊆ K) (n : Counts K) : Counts H :=
  fun e => n ⟨e.val, h e.property⟩

/-- Projective consistency, for every bounded signed test. -/
theorem test_project (hβ : 0 ≤ β) (h : H ⊆ K) (A : Bits Site)
    (f : Counts H → ℝ) {M : ℝ} (hf : ∀ q, |f q| ≤ M) :
    test β K A (fun n => f (project h n)) = test β H A f :=
  tendsto_nhds_unique
    (finiteTest_tendsto hβ K A (fun n => f (project h n)) (fun n => hf (project h n)))
    (finiteTest_tendsto hβ H A f hf)

/-- Total variation in the convention without the factor one half. -/
theorem finiteLaw_tv (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) :
    Tendsto (fun S => ∑' q, |finiteLaw β H A S q - law β H A q|) atTop (𝓝 0) := by
  have hw := (hasSum_weight (fun _ : H => β)).summable
  have ht : Tendsto (fun S => ∑' q, |finiteLaw β H A S q - law β H A q|) atTop
      (𝓝 (∑' _q : Counts H, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun S q => |finiteLaw β H A S q - law β H A q|) (hw.add hw) ?_
      (Eventually.of_forall fun S q => ?_)
    · intro q
      simpa only [sub_self,abs_zero] using
        ((finiteLaw_tendsto hβ H A q).sub_const (law β H A q)).abs
    · have hn := finiteLaw_bounds hβ H A S q
      have hm := law_bounds hβ H A q
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hn.1, abs_of_nonneg hm.1]
      exact add_le_add hn.2 hm.2
  simpa only [tsum_zero] using ht

end
end IsingLattice.Cylinder
