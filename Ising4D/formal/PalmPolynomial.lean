import Ising4D.formal.PalmLawMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Polynomial tests of the exponential of a nonnegative variable

Convergence of all nonnegative Laplace parameters supplies these
tests by linearity. The comparison with a bounded continuous test
keeps a pointwise error which may grow in the far tail.
-/

namespace IsingLattice.PalmEstimate

open MeasureTheory Filter Real
open scoped Classical Topology ENNReal
noncomputable section

variable {β s a t : ℝ} {μ : Measure ℝ}

open scoped BoundedContinuousFunction
open Polynomial

variable {f : ℝ →ᵇ ℝ} {δ : ℝ} {p q : Polynomial ℝ}

def polyTest (p : Polynomial ℝ) (x : ℝ) := p.eval (exp (-x))

theorem polyTest_add (p q : Polynomial ℝ) :
    polyTest (p+q) = fun x => polyTest p x + polyTest q x := by
  funext x
  rw [polyTest,Polynomial.eval_add]
  rfl

theorem polyTest_term (n : ℕ) (a : ℝ) :
    polyTest (Polynomial.monomial n a) = fun x => a * exp (-(n*x)) := by
  funext x
  rw [polyTest,Polynomial.eval_monomial,← Real.exp_nat_mul,mul_neg]

theorem polyTest_integrable [IsFiniteMeasure μ] (hn : ∀ᵐ x ∂μ, 0 ≤ x) (p : Polynomial ℝ) :
    MeasureTheory.Integrable (polyTest p) μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [polyTest_add]
    exact hp.add hq
  | monomial n a =>
    rw [polyTest_term]
    exact (laplace_integrable hn (Nat.cast_nonneg n)).const_mul a

theorem polyTest_tendsto {ν : ProbabilityMeasure ℝ} {ι : Type*} {l : Filter ι}
    {m : ι → ProbabilityMeasure ℝ}
    (hn : ∀ i, ∀ᵐ x ∂(m i : Measure ℝ), 0 ≤ x)
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x)
    (ht : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun i => ∫ x, exp (-(s*x)) ∂(m i : Measure ℝ)) l
        (𝓝 (∫ x, exp (-(s*x)) ∂(ν : Measure ℝ)))) (p : Polynomial ℝ) :
    Tendsto (fun i => ∫ x, polyTest p x ∂(m i : Measure ℝ)) l
      (𝓝 (∫ x, polyTest p x ∂(ν : Measure ℝ))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [polyTest_add,integral_add (polyTest_integrable hν p) (polyTest_integrable hν q),
      integral_add (polyTest_integrable (hn _) p) (polyTest_integrable (hn _) q)]
    exact hp.add hq
  | monomial n a =>
    simp only [polyTest_term,integral_const_mul]
    exact (ht n (Nat.cast_nonneg n)).const_mul a

theorem polyTest_error [IsProbabilityMeasure μ] (hn : ∀ᵐ x ∂μ, 0 ≤ x) (hs : 0 ≤ s)
    (h : ∀ x : ℝ, 0 ≤ x → |f x - polyTest p x| ≤ δ + ‖f‖*(1-exp (-(s*x)))) :
    |(∫ x, f x ∂μ) - (∫ x, polyTest p x ∂μ)| ≤
      δ + ‖f‖*(1-(∫ x, exp (-(s*x)) ∂μ)) := by
  have hf := f.integrable μ
  have hp := polyTest_integrable hn p
  have hl := laplace_integrable hn hs
  have hi : MeasureTheory.Integrable (fun x => 1-exp (-(s*x))) μ :=
    (integrable_const (μ := μ) (1:ℝ)).sub hl
  have he := (integrable_const (μ := μ) δ).add (hi.const_mul ‖f‖)
  rw [← integral_sub hf hp]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono_ae (hf.sub hp).abs he (hn.mono h)).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const δ) (hi.const_mul ‖f‖),integral_const_mul,
    integral_sub (integrable_const (1:ℝ)) hl]
  simp

def damp (f : ℝ →ᵇ ℝ) (s x : ℝ) : ℝ := x^s * f (-log x)

theorem damp_continuous (f : ℝ →ᵇ ℝ) (hs : 0 < s) : Continuous (damp f s) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have ht := (Real.continuous_rpow_const hs.le).continuousAt (x := 0)
    have hv : Tendsto (fun x : ℝ => ‖x^s‖ * ‖f‖) (𝓝 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hs.ne',norm_zero,zero_mul] using ht.norm.mul_const ‖f‖
    unfold ContinuousAt
    rw [show damp f s 0 = 0 by rw [damp,Real.zero_rpow hs.ne',zero_mul]]
    apply squeeze_zero_norm' _ hv
    apply Eventually.of_forall
    intro y
    rw [damp,norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  · exact (Real.continuous_rpow_const hs.le).continuousAt.mul
      (f.continuous.continuousAt.comp (Real.continuousAt_log hx).neg)

theorem damp_exponential (f : ℝ →ᵇ ℝ) (s x : ℝ) :
    damp f s (exp (-x)) = exp (-(s*x))*f x := by
  rw [damp,Real.rpow_def_of_pos (exp_pos _),log_exp,neg_neg,neg_mul,mul_comm x s]


end
end IsingLattice.PalmEstimate
