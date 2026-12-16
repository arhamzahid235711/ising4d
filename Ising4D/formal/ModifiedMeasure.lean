import Ising4D.formal.CurrentMeasure
import Ising4D.formal.FiniteModification
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Current measures under arbitrary lattice reductions

The finite tests of an inhomogeneous ferromagnetic lattice determine
a unique measure on the full count space. Its total mass is the spin
correlation. No division by that correlation occurs even for a source
adjacent only to zero-strength bonds.
-/

namespace IsingLattice.Cylinder.Modified

noncomputable section

open MeasureTheory IsingCurrent CurrentSwitch Filter
open scoped Classical ENNReal

variable {κ : Edge → ℝ} {β M : ℝ} {H : Finset Edge}

def density (κ : Edge → ℝ) (H : Finset Edge) (A : Bits Site) (n : Counts H) : ℝ :=
  weight (inside κ H) n * freeSpin (outside κ H) (A + (windowGraph H).boundary n) /
    raw κ H 0 (fun _ => 1)

theorem density_bounds (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) (n : Counts H) :
    0 ≤ density κ H A n ∧ density κ H A n ≤ weight (inside κ H) n := by
  have hw := weight_nonneg (inside κ H) (fun e => hκ _) n
  have h := outside_nonneg hκ H
  have hr := raw_den_le hκ H
  exact ⟨div_nonneg (mul_nonneg hw (freeSpin_nonneg h _)) (zero_le_one.trans hr),
    (div_le_iff₀ (zero_lt_one.trans_le hr)).mpr
      ((mul_le_of_le_one_right hw (freeSpin_le h _)).trans (le_mul_of_one_le_right hw hr))⟩

theorem density_summable (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) (H : Finset Edge) :
    Summable (density κ H A) :=
  Summable.of_nonneg_of_le (fun n => (density_bounds hκ A n).1)
    (fun n => (density_bounds hκ A n).2) (hasSum_weight (inside κ H)).summable

theorem tested_tsum (κ : Edge → ℝ) (A : Bits Site) (f : Counts H → ℝ) :
    tested κ H A f = ∑' n, density κ H A n * f n := by
  simp only [tested,density,div_mul_eq_mul_div,tsum_div_const]
  rfl

def projection (κ : Edge → ℝ) (A : Bits Site) (H : Finset Edge) : Measure (Counts H) :=
  atomic (density κ H A)

theorem projection_apply (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) (U : Set (Counts H)) :
    projection κ A H U = ENNReal.ofReal (tested κ H A (fun n => if n ∈ U then 1 else 0)) := by
  rw [tested_tsum]
  refine atomic_apply _ U (fun n => (density_bounds hκ A n).1) ?_
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (density_summable hκ A H)
  all_goals split <;> simp [(density_bounds hκ A _).1]

theorem projection_univ (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) (H : Finset Edge) :
    projection κ A H Set.univ = ENNReal.ofReal (freeSpin κ A) := by
  rw [projection_apply hκ]
  simp only [Set.mem_univ,if_true,tested_one hκ]

theorem projection_finite (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) (H : Finset Edge) :
    IsFiniteMeasure (projection κ A H) :=
  ⟨by rw [projection_univ hκ]; exact ENNReal.ofReal_lt_top⟩

theorem projection_projective (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) :
    IsProjectiveMeasureFamily (α := fun _ : Edge => ℕ) (projection κ A) := by
  intro K L h
  ext U hU
  rw [Measure.map_apply (measurable_of_countable _) hU, projection_apply hκ,projection_apply hκ]
  exact congrArg ENNReal.ofReal (tested_project hκ h A _ (indicator_bound U)).symm

def current (κ : Edge → ℝ) (A : Bits Site) : Measure (Counts Edge) :=
  if hκ : ∀ e, 0 ≤ κ e then
    letI := projection_finite hκ A
    DiscreteExtension.extension (projection_projective hκ A)
  else 0

theorem current_projective (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) :
    IsProjectiveLimit (α := fun _ : Edge => ℕ) (current κ A) (projection κ A) := by
  letI := projection_finite hκ A
  rw [current,dif_pos hκ]
  exact DiscreteExtension.extension_spec (projection_projective hκ A)

theorem current_unique (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) (μ : Measure (Counts Edge))
    (hμ : IsProjectiveLimit (α := fun _ : Edge => ℕ) μ (projection κ A)) :
    μ = current κ A := by
  letI := projection_finite hκ A
  exact hμ.unique (current_projective hκ A)

theorem current_total (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) :
    current κ A Set.univ = ENNReal.ofReal (freeSpin κ A) := by
  rw [(current_projective hκ A).measure_univ_eq ∅,projection_univ hκ]

instance current_finite (κ : Edge → ℝ) (A : Bits Site) : IsFiniteMeasure (current κ A) := by
  by_cases hκ : ∀ e, 0 ≤ κ e
  · exact ⟨by rw [current_total hκ]; exact ENNReal.ofReal_lt_top⟩
  · rw [current,dif_neg hκ]
    infer_instance

theorem current_const (hβ : 0 ≤ β) (A : Bits Site) :
    current (fun _ => β) A = Cylinder.measure β A := by
  apply measure_unique hβ A
  intro L
  rw [current_projective (fun _ => hβ)]
  ext U
  rw [projection_apply (fun _ => hβ),marginal_apply hβ]
  exact congrArg ENNReal.ofReal (tendsto_nhds_unique
    (tested_tendsto (fun _ => hβ) A (fun _ n => if n ∈ U then 1 else 0)
      (fun n => if n ∈ U then 1 else 0) (fun _ => indicator_bound U)
      (fun _ => tendsto_const_nhds))
    (finiteTest_tendsto hβ L A _ (indicator_bound U)))

theorem bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))

theorem integral_projection (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site)
    (f : Counts H → ℝ) (hf : ∀ n, |f n| ≤ M) :
    ∫ n, f n ∂projection κ A H = tested κ H A f := by
  letI := projection_finite hκ A H
  rw [integral_countable' (bounded_integrable (measurable_of_countable f) hf),tested_tsum]
  refine tsum_congr fun n => ?_
  rw [Measure.real,projection,atomic_singleton,ENNReal.toReal_ofReal
    (density_bounds hκ A n).1,smul_eq_mul]

theorem integral_current (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site)
    (f : Counts H → ℝ) (hf : ∀ n, |f n| ≤ M) :
    ∫ n, f (H.restrict (π := fun _ => ℕ) n) ∂current κ A = tested κ H A f := by
  rw [← integral_map (Finset.measurable_restrict H).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable,current_projective hκ A H]
  exact integral_projection hκ A f hf

end
end IsingLattice.Cylinder.Modified
