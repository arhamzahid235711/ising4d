import Ising4D.formal.PalmRadii
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# The law of the scaled common-site count

At a root z, the atoms are the actual counts divided by twice the
full visit bubble. Their weights are the product of the two marked
component probabilities. Coincident count values are summed.
-/

namespace IsingLattice.PalmEstimate

open MeasureTheory Filter Real
open scoped Classical Topology ENNReal
noncomputable section

variable {β s a t : ℝ} {μ : Measure ℝ}

def scaledCount (β : ℝ) (P : PalmPair) : ℝ := fullCount P / (2*fullVisitBubble β)

def countLaw (β : ℝ) (z : Site) : Measure ℝ :=
  Measure.sum fun P => ENNReal.ofReal (commonLaw β z P) • Measure.dirac (scaledCount β P)

theorem countLaw_probability (hβ : 0 ≤ β) (hs : Summable (G β)) (z : Site) :
    IsProbabilityMeasure (countLaw β z) := by
  constructor
  rw [countLaw,Measure.sum_apply_of_countable]
  simp only [Measure.smul_apply,Measure.dirac_apply,Set.indicator_univ,Pi.one_apply,
    smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (commonLaw_nonneg hβ z)
    (commonLaw_mass hβ hs z).summable,(commonLaw_mass hβ hs z).tsum_eq,ENNReal.ofReal_one]

theorem scaledCount_nonneg (β : ℝ) (P : PalmPair) : 0 ≤ scaledCount β P := by
  have h : 0 ≤ fullClock β := tsum_nonneg (fun _ => sq_nonneg _)
  unfold scaledCount fullCount fullVisitBubble
  positivity

theorem countLaw_nonneg (β : ℝ) (z : Site) : ∀ᵐ x ∂countLaw β z, 0 ≤ x := by
  rw [ae_iff,countLaw,Measure.sum_apply_of_countable]
  rw [ENNReal.tsum_eq_zero]
  intro P
  simp [Measure.smul_apply,Measure.dirac_apply,scaledCount_nonneg]

theorem countLaw_integral (hβ : 0 ≤ β) (z : Site) (f : ℝ → ℝ)
    (hi : MeasureTheory.Integrable f (countLaw β z)) :
    (∫ x, f x ∂countLaw β z) = ∑' P, commonLaw β z P * f (scaledCount β P) := by
  rw [countLaw,integral_sum_measure hi]
  exact tsum_congr fun P => by
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (commonLaw_nonneg hβ _ _)]
    rfl

theorem laplace_integrable [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hs : 0 ≤ s) :
    MeasureTheory.Integrable (fun x => exp (-(s*x))) μ := by
  apply (integrable_const (1:ℝ)).mono' (show Continuous (fun x => exp (-(s*x))) by fun_prop).aestronglyMeasurable
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hx))

theorem countLaw_transform (hβ : 0 ≤ β) (hs : Summable (G β)) (z : Site) (ha : 0 ≤ a) :
    (∫ x, exp (-(a*x)) ∂countLaw β z) =
      fullTransform β (a/(2*fullVisitBubble β)) := by
  letI := countLaw_probability hβ hs z
  rw [countLaw_integral hβ z _ (laplace_integrable (countLaw_nonneg β z) ha),
    ← rooted_transform hβ z]
  refine tsum_congr fun P => ?_
  rw [scaledCount,palmExp]
  congr 3
  ring

theorem countLaw_transform_limit (z : Site) (ha : 0 ≤ a) :
    Tendsto (fun t => ∫ x, exp (-(a*x)) ∂countLaw (betaC-t) z)
      (𝓝[>] 0) (𝓝 (1/(1+a)^2)) := by
  refine (transform_limit a ha).congr' ?_
  filter_upwards [CutoffRange.eventually] with t ht
  exact (countLaw_transform ht.subcritical.1 ht.subcritical.2.2 z ha).symm


end
end IsingLattice.PalmEstimate
