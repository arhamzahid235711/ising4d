import Ising4D.formal.PalmRadii
import Ising4D.formal.ModifiedMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Inverse moments of an integer count on a probability space

Disintegrating over count values makes the existing dyadic
lower-tail estimate apply to the actual infinite product of laws.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {β θ H K δ η ε σ : ℝ} {L R U M : ℕ} {o : Site}

open PalmEstimate Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℕ} {a p u : ℝ}

def valueEvent (X : Ω → ℕ) (k : ℕ) := {x | X x = k}

theorem valueEvent_measurable (hX : Measurable X) (k : ℕ) :
    MeasurableSet (valueEvent X k) :=
  hX (measurableSet_singleton k)

omit [MeasurableSpace Ω] in
theorem valueEvent_disjoint (X : Ω → ℕ) : Pairwise (Function.onFun Disjoint (valueEvent X)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hx hy => h (Eq.trans (Eq.symm hx) hy)

omit [MeasurableSpace Ω] in
theorem valueEvent_cover (X : Ω → ℕ) : (⋃ k, valueEvent X k) = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨X x,rfl⟩

theorem valueEvent_total (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X) :
    HasSum (fun k => μ.real (valueEvent X k)) 1 := by
  have he : ∑' k, μ (valueEvent X k) = 1 := by
    rw [← measure_iUnion (valueEvent_disjoint X) (valueEvent_measurable hX),valueEvent_cover,
      measure_univ]
  have ht := (ENNReal.summable_toReal (ne_of_eq_of_ne he ENNReal.one_ne_top)).hasSum
  rwa [← ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ (valueEvent X k)),he,ENNReal.toReal_one] at ht

def valueWeights (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X) :
    PalmWeights ℕ :=
  ⟨fun k => μ.real (valueEvent X k),fun _ => measureReal_nonneg,valueEvent_total μ hX⟩

theorem valueWeights_avg (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X)
    (f : ℕ → ℝ) (hb : ∀ x, |f (X x)| ≤ K) :
    (valueWeights μ hX).avg f = ∫ x, f (X x) ∂μ := by
  have hi : MeasureTheory.Integrable (fun x => f (X x)) μ :=
    Modified.bounded_integrable ((measurable_of_countable f).comp hX) hb
  have hu := integral_iUnion (valueEvent_measurable hX) (valueEvent_disjoint X)
    (hi.integrableOn (s := ⋃ k, valueEvent X k))
  rw [valueEvent_cover,setIntegral_univ] at hu
  rw [hu]
  refine tsum_congr fun k => ?_
  have he : Set.EqOn (fun x => f (X x)) (fun _ => f k) (valueEvent X k) :=
    fun _ hx => congrArg f hx
  rw [setIntegral_congr_fun (valueEvent_measurable hX k) he,setIntegral_const]
  rfl

theorem valueWeights_support (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X)
    (hx : ∀ x, 1 ≤ X x) : CountSupport (valueWeights μ hX) Nat.cast := by
  intro k hk
  by_contra! h
  have hg : k < 1 := by exact_mod_cast h
  have he : valueEvent X k = ∅ := Set.eq_empty_of_forall_not_mem fun x hp =>
    not_le_of_gt hg ((show X x = k from hp) ▸ hx x)
  apply hk
  change μ.real (valueEvent X k) = 0
  rw [he,measureReal_empty]

theorem valueWeights_low (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X)
    (u : ℝ) :
    (valueWeights μ hX).avg (fun k => below u (k:ℝ)) =
      μ.real {x | (X x:ℝ) ≤ u} := by
  have hi : Measurable (fun x => (X x:ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hX
  rw [← integral_indicator_one (measurableSet_le hi measurable_const),
    valueWeights_avg μ hX _ (K := 1)]
  · rfl
  · intro x
    exact (abs_of_nonneg (below_bounds _ _).1).trans_le (below_bounds _ _).2

theorem valueWeights_inverse (hX : Measurable X) (hx : ∀ x, 1 ≤ X x)
    (ha : 0 < a) (hp : 0 ≤ p) (hσ : p < σ) (hK : 0 ≤ K)
    (ht : ∀ u : ℝ, 0 < u → μ.real {x | (X x:ℝ) ≤ u} ≤ K*(u/a)^σ) :
    (∫ x, (a / (X x:ℝ))^p ∂μ) ≤ momentBudget K p σ := by
  have hb (x : Ω) : |(a/(X x:ℝ))^p| ≤ a^p := by
    rw [abs_of_nonneg (by positivity)]
    exact rpow_le_rpow (by positivity) (div_le_self ha.le (by exact_mod_cast hx x)) hp
  have he := valueWeights_avg μ hX (fun k => (a/(k:ℝ))^p) hb
  rw [← he]
  apply inverse_moment (valueWeights μ hX) Nat.cast (valueWeights_support μ hX hx) _ ha hK hp hσ
  intro u hu
  rw [valueWeights_low μ hX]
  exact ht u hu


end
end IsingLattice.Cylinder
