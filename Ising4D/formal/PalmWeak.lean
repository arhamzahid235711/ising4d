import Ising4D.formal.PalmPolynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# An elementary weak convergence criterion for nonnegative laws

Damp a bounded continuous test f by exp(-s x) before using polynomial
approximation in y = exp(-x). The damped function extends continuously
to y = 0. The original and damped expectations differ by at most
the test norm times one minus the Laplace transform at s.
-/

namespace IsingLattice.PalmEstimate

open MeasureTheory Filter Real
open scoped Classical Topology ENNReal
noncomputable section

variable {β s a t : ℝ} {μ : Measure ℝ}

open scoped BoundedContinuousFunction
open Polynomial

theorem damp_approximation (f : ℝ →ᵇ ℝ) (hs : 0 < s) {δ : ℝ} (hd : 0 < δ) :
    ∃ p : Polynomial ℝ, ∀ x : ℝ, 0 ≤ x →
      |f x - polyTest p x| ≤ δ + ‖f‖*(1-exp (-(s*x))) := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1
    (damp f s) (damp_continuous f hs).continuousOn δ hd
  refine ⟨p,?_⟩
  intro x hx
  have hm : exp (-x) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
  have he := hp _ hm
  rw [damp_exponential,abs_sub_comm] at he
  rw [add_comm]
  apply (abs_sub_le _ (exp (-(s*x))*f x) _).trans
  apply add_le_add _ he.le
  have hn : 0 ≤ 1-exp (-(s*x)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hx)))
  rw [show f x - exp (-(s*x))*f x = f x * (1-exp (-(s*x))) by ring,
    abs_mul,abs_of_nonneg hn]
  rw [← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) hn

theorem weak_of_laplace {ν : ProbabilityMeasure ℝ} {ι : Type*} {l : Filter ι}
    {m : ι → ProbabilityMeasure ℝ}
    (hn : ∀ i, ∀ᵐ x ∂(m i : Measure ℝ), 0 ≤ x)
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x)
    (h₀ : Tendsto (fun s : ℝ => ∫ x, exp (-(s*x)) ∂(ν : Measure ℝ)) (𝓝[>] 0) (𝓝 1))
    (ht : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun i => ∫ x, exp (-(s*x)) ∂(m i : Measure ℝ)) l
        (𝓝 (∫ x, exp (-(s*x)) ∂(ν : Measure ℝ)))) :
    Tendsto m l (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hv : Tendsto (fun s : ℝ => ‖f‖ * (1-(∫ x, exp (-(s*x)) ∂(ν : Measure ℝ))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (h₀.const_sub 1).const_mul ‖f‖
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hq⟩ := (hp.and (hv.eventually_lt_const (by positivity : 0 < ε/6))).exists
  obtain ⟨p,hp⟩ := damp_approximation f hs (by positivity : 0 < ε/6)
  have hq' := ((ht s hs.le).const_sub 1).const_mul ‖f‖
  have hpt := polyTest_tendsto hn hν ht p
  filter_upwards [hq'.eventually_lt_const hq,
    Metric.tendsto_nhds.mp hpt (ε/3) (by positivity)] with i hi hj
  rw [Real.dist_eq] at hj ⊢
  have he := polyTest_error hν hs.le hp
  have he' := polyTest_error (hn i) hs.le hp
  rw [abs_sub_comm] at he
  apply lt_of_le_of_lt (abs_sub_le _ (∫ x, polyTest p x ∂(m i : Measure ℝ)) _)
  apply lt_of_le_of_lt (add_le_add he' (abs_sub_le _ (∫ x, polyTest p x ∂(ν : Measure ℝ)) _))
  linarith only [hi,hj,he,hq]


end
end IsingLattice.PalmEstimate
