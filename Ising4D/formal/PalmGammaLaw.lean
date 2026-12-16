import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The Gamma law with shape two and rate one

The transform is obtained by changing the rate in the density and
using exact normalisation at every positive rate.
-/

namespace IsingLattice.PalmEstimate

open MeasureTheory Filter Real
open scoped Classical Topology ENNReal
noncomputable section

variable {β s a t : ℝ} {μ : Measure ℝ}

open ProbabilityTheory

def gammaLaw : ProbabilityMeasure ℝ :=
  ⟨gammaMeasure 2 1,isProbabilityMeasureGamma (by norm_num) (by norm_num)⟩

theorem gammaLaw_density (x : ℝ) :
    gammaPDFReal 2 1 x = if 0 < x then x * exp (-x) else 0 := by
  have hg : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.Gamma_add_one one_ne_zero,Real.Gamma_one,one_mul]
  rw [gammaPDFReal,hg]
  rcases lt_trichotomy 0 x with h|h|h
  · simp [h,h.le,show (2:ℝ)-1=1 by norm_num]
  · subst x
    simp [show (2:ℝ)-1=1 by norm_num]
  · simp [not_le_of_gt h,not_lt_of_ge h.le]

theorem gammaLaw_nonneg : ∀ᵐ x ∂(gammaLaw : Measure ℝ), 0 ≤ x := by
  change ∀ᵐ x ∂(volume.withDensity (gammaPDF 2 1)), 0 ≤ x
  have hm : Measurable (gammaPDF 2 1) := (measurable_gammaPDFReal 2 1).ennreal_ofReal
  rw [ae_withDensity_iff hm]
  exact ae_of_all _ fun _ h => le_of_not_gt fun hx => h (gammaPDF_of_neg hx)

theorem gamma_integral (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaMeasure 2 a) = ∫ x, gammaPDFReal 2 a x * f x := by
  have hm : Measurable (gammaPDF 2 a) := (measurable_gammaPDFReal 2 a).ennreal_ofReal
  have hf : ∀ᵐ x ∂volume, gammaPDF 2 a x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [gammaMeasure,integral_withDensity_eq_integral_toReal_smul hm hf]
  simp only [smul_eq_mul,gammaPDF,ENNReal.toReal_ofReal
    (gammaPDFReal_nonneg (by norm_num : (0:ℝ)<2) ha _)]

theorem gammaLaw_transform (hs : 0 ≤ s) :
    (∫ x, exp (-(s*x)) ∂(gammaLaw : Measure ℝ)) = 1/(1+s)^2 := by
  have hp : 0 < 1+s := by linarith
  letI := isProbabilityMeasureGamma (by norm_num : (0:ℝ)<2) hp
  have ht : (∫ x, gammaPDFReal 2 (1+s) x) = 1 := by
    have he := gamma_integral hp (fun _ => 1)
    simpa using he.symm
  change (∫ x, exp (-(s*x)) ∂gammaMeasure 2 1) = _
  rw [gamma_integral zero_lt_one]
  trans ∫ x, (1/(1+s)^2)*gammaPDFReal 2 (1+s) x
  · apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : 0 ≤ x
    · simp only [gammaPDFReal,if_pos hx,one_mul,one_rpow,Real.rpow_two]
      rw [mul_assoc (_ * _),← Real.exp_add,show -x + -(s*x) = -((1+s)*x) by ring]
      field_simp
      ring
    · simp [gammaPDFReal,hx]
  · rw [integral_const_mul,ht,mul_one]


end
end IsingLattice.PalmEstimate
