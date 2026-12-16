import Ising4D.formal.DiscreteExtension
import Ising4D.formal.PairCylinder
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The free current on the full nearest-neighbour edge set

The measure of all configurations with source mask A is the infinite
free spin correlation for A. For two independent currents the product
measure on count configurations gives the same pair tests as the limits
from finite volumes. Division by a source correlation is used only for
the separate probability normalisation.
-/

namespace IsingLattice.Cylinder

noncomputable section

open MeasureTheory IsingCurrent CurrentSwitch
open scoped Classical ENNReal

section Atomic

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

def atomic (w : α → ℝ) : Measure α :=
  Measure.sum fun q => ENNReal.ofReal (w q) • Measure.dirac q

theorem atomic_singleton (w : α → ℝ) (q : α) : atomic w {q} = ENNReal.ofReal (w q) := by
  rw [atomic,Measure.sum_apply_of_countable,tsum_eq_single q]
  · simp
  · intro p hp
    simp [Measure.smul_apply,Measure.dirac_apply,hp]

theorem atomic_apply (w : α → ℝ) (U : Set α) (hn : ∀ q, 0 ≤ w q)
    (hs : Summable (fun q => w q * if q ∈ U then 1 else 0)) :
    atomic w U = ENNReal.ofReal (∑' q, w q * if q ∈ U then 1 else 0) := by
  have h (q : α) : 0 ≤ w q * if q ∈ U then 1 else 0 := by
    split <;> simp [hn]
  rw [atomic,Measure.sum_apply_of_countable,ENNReal.ofReal_tsum_of_nonneg h hs]
  refine tsum_congr fun q => ?_
  by_cases hq : q ∈ U <;> simp [Measure.smul_apply,Measure.dirac_apply,hq]

theorem atomic_prod (w v : α → ℝ) (hn : ∀ q, 0 ≤ w q) [SFinite (atomic v)] :
    (atomic w).prod (atomic v) = atomic (fun p : α × α => w p.1 * v p.2) := by
  apply Measure.ext_of_singleton
  rintro ⟨n,m⟩
  have he : {(n,m)} = ({n} : Set α) ×ˢ ({m} : Set α) := by simp
  rw [atomic_singleton,he,Measure.prod_prod,atomic_singleton,atomic_singleton,
    ENNReal.ofReal_mul (hn _)]

end Atomic

variable {β : ℝ}

/-- A sourceless-normalised measure on all count assignments to H. -/
def marginal (β : ℝ) (A : Bits Site) (H : Finset Edge) : Measure (Counts H) :=
  atomic (law β H A)

theorem indicator_bound {α : Type*} (U : Set α) (q : α) :
    |if q ∈ U then (1 : ℝ) else 0| ≤ 1 := by split <;> simp

theorem marginal_apply (hβ : 0 ≤ β) (A : Bits Site) (H : Finset Edge) (U : Set (Counts H)) :
    marginal β A H U = ENNReal.ofReal (test β H A (fun n => if n ∈ U then 1 else 0)) :=
  atomic_apply (law β H A) U (fun n => (law_bounds hβ H A n).1)
    (law_test_summable hβ H A _ (indicator_bound U))

theorem marginal_univ (hβ : 0 ≤ β) (A : Bits Site) (H : Finset Edge) :
    marginal β A H Set.univ = ENNReal.ofReal (freeCorr β A) := by
  rw [marginal_apply hβ]
  simp only [test,Set.mem_univ,if_true,mul_one,law_total hβ]

theorem marginal_finite (hβ : 0 ≤ β) (A : Bits Site) (H : Finset Edge) :
    IsFiniteMeasure (marginal β A H) :=
  ⟨by rw [marginal_univ hβ]; exact ENNReal.ofReal_lt_top⟩

theorem marginal_projective (hβ : 0 ≤ β) (A : Bits Site) :
    IsProjectiveMeasureFamily (α := fun _ : Edge => ℕ) (marginal β A) := by
  intro K H h
  ext U hU
  rw [Measure.map_apply (measurable_of_countable _) hU, marginal_apply hβ,marginal_apply hβ]
  exact congrArg ENNReal.ofReal
    (test_project hβ h A _ (indicator_bound U)).symm

/-- The infinite-volume current mass with source A at a nonnegative
temperature parameter β. Negative values lie outside the model. -/
def measure (β : ℝ) (A : Bits Site) : Measure (Counts Edge) :=
  if hβ : 0 ≤ β then
    letI := marginal_finite hβ A
    DiscreteExtension.extension (marginal_projective hβ A)
  else 0

theorem measure_projective (hβ : 0 ≤ β) (A : Bits Site) :
    IsProjectiveLimit (α := fun _ : Edge => ℕ) (measure β A) (marginal β A) := by
  letI := marginal_finite hβ A
  rw [measure,dif_pos hβ]
  exact DiscreteExtension.extension_spec (marginal_projective hβ A)

theorem measure_unique (hβ : 0 ≤ β) (A : Bits Site) (μ : Measure (Counts Edge))
    (hμ : IsProjectiveLimit (α := fun _ : Edge => ℕ) μ (marginal β A)) :
    μ = measure β A := by
  letI := marginal_finite hβ A
  exact hμ.unique (measure_projective hβ A)

theorem measure_total (hβ : 0 ≤ β) (A : Bits Site) :
    measure β A Set.univ = ENNReal.ofReal (freeCorr β A) := by
  rw [(measure_projective hβ A).measure_univ_eq ∅,marginal_univ hβ]

instance measure_finite (β : ℝ) (A : Bits Site) : IsFiniteMeasure (measure β A) := by
  by_cases hβ : 0 ≤ β
  · exact ⟨by rw [measure_total hβ]; exact ENNReal.ofReal_lt_top⟩
  · rw [measure,dif_neg hβ]
    infer_instance

theorem measure_cylinder (hβ : 0 ≤ β) (A : Bits Site) (H : Finset Edge) (U : Set (Counts H)) :
    measure β A (cylinder (α := fun _ => ℕ) H U) =
      ENNReal.ofReal (test β H A (fun n => if n ∈ U then 1 else 0)) := by
  rw [(measure_projective hβ A).measure_cylinder H (Set.to_countable U).measurableSet,
    marginal_apply hβ]

/-- A separate probability law is meaningful for positive source mass. -/
def probability (β : ℝ) (A : Bits Site) : Measure (Counts Edge) :=
  (ENNReal.ofReal (freeCorr β A))⁻¹ • measure β A

theorem probability_isProbability (hβ : 0 ≤ β) (A : Bits Site) (hA : 0 < freeCorr β A) :
    IsProbabilityMeasure (probability β A) := by
  constructor
  rw [probability,Measure.smul_apply,measure_total hβ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top

theorem marginal_prod_apply (hβ : 0 ≤ β) (A B : Bits Site) (H : Finset Edge)
    (U : Set (Counts H × Counts H)) :
    ((marginal β A H).prod (marginal β B H)) U =
      ENNReal.ofReal (pairTest β H A B (fun n m => if (n,m) ∈ U then 1 else 0)) := by
  letI : IsFiniteMeasure (atomic (law β H B)) := marginal_finite hβ B H
  have hu (n m : Counts H) : |if (n,m) ∈ U then (1 : ℝ) else 0| ≤ 1 := indicator_bound U _
  rw [marginal,marginal,atomic_prod _ _ (fun n => (law_bounds hβ H A n).1),
    pairTest_eq_tsum hβ _ _ _ _ hu]
  exact atomic_apply _ U (fun p => mul_nonneg (law_bounds hβ H A p.1).1
    (law_bounds hβ H B p.2).1) (pairTest_summable hβ H A B _ hu)

def pairCylinder (H : Finset Edge) (U : Set (Counts H × Counts H)) :
    Set (Counts Edge × Counts Edge) :=
  Prod.map (H.restrict (π := fun _ => ℕ)) (H.restrict (π := fun _ => ℕ)) ⁻¹' U

theorem pairCylinder_measurable (H : Finset Edge) (U : Set (Counts H × Counts H)) :
    MeasurableSet (pairCylinder H U) :=
  (Set.to_countable U).measurableSet.preimage
    ((Finset.measurable_restrict H).prodMap (Finset.measurable_restrict H))

theorem measure_pairCylinder (hβ : 0 ≤ β) (A B : Bits Site) (H : Finset Edge)
    (U : Set (Counts H × Counts H)) :
    ((measure β A).prod (measure β B)) (pairCylinder H U) =
      ENNReal.ofReal (pairTest β H A B (fun n m => if (n,m) ∈ U then 1 else 0)) := by
  have hr := Finset.measurable_restrict (X := fun _ => ℕ) H
  rw [pairCylinder, ← Measure.map_apply (hr.prodMap hr) (Set.to_countable U).measurableSet,
    ← Measure.map_prod_map _ _ hr hr,measure_projective hβ A H,measure_projective hβ B H]
  exact marginal_prod_apply hβ A B H U

end
end IsingLattice.Cylinder
