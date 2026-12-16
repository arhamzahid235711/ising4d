import Ising4D.formal.PalmWeak
import Ising4D.formal.PalmGammaLaw

/-!
# Weak Gamma limit for two independent marked components

The parameter is βc − t and t tends to zero through positive values.
The conclusion is convergence in the weak topology on probability
measures, for every fixed root. The reciprocal convergence is a
separate assertion with a separate proof.
-/

namespace IsingLattice.PalmEstimate

open MeasureTheory Filter Real
open scoped Classical Topology ENNReal
noncomputable section

variable {β s a t : ℝ} {μ : Measure ℝ}

/-- Probability packaging. Outside the nonnegative summable region
the arbitrary value δ₀ is unused in the limit. -/
def countProbability (β : ℝ) (z : Site) : ProbabilityMeasure ℝ :=
  if h : 0 ≤ β ∧ Summable (G β) then
    ⟨countLaw β z,countLaw_probability h.1 h.2 z⟩
  else ⟨Measure.dirac 0,inferInstance⟩

theorem countProbability_eq (hβ : 0 ≤ β) (hs : Summable (G β)) (z : Site) :
    (countProbability β z : Measure ℝ) = countLaw β z := by
  rw [countProbability,dif_pos ⟨hβ,hs⟩]
  rfl

theorem countProbability_nonneg (β : ℝ) (z : Site) :
    ∀ᵐ x ∂(countProbability β z : Measure ℝ), 0 ≤ x := by
  by_cases h : 0 ≤ β ∧ Summable (G β)
  · rw [countProbability_eq h.1 h.2]
    exact countLaw_nonneg β z
  · have he : (countProbability β z : Measure ℝ) = Measure.dirac 0 := by
      rw [countProbability,dif_neg h]
      rfl
    rw [he,ae_dirac_eq]
    exact le_refl (0 : ℝ)

theorem gammaLaw_continuity :
    Tendsto (fun s : ℝ => ∫ x, exp (-(s*x)) ∂(gammaLaw : Measure ℝ))
      (𝓝[>] 0) (𝓝 1) := by
  have ht : ContinuousAt (fun s : ℝ => 1/(1+s)^2) 0 := by fun_prop (disch := norm_num)
  have ht' : Tendsto (fun s : ℝ => 1/(1+s)^2) (𝓝[>] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt] using ht.continuousWithinAt (s := Set.Ioi (0:ℝ))
  refine ht'.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  exact (gammaLaw_transform (show 0 < s from hs).le).symm

theorem gamma_limit (z : Site) :
    Tendsto (fun t => countProbability (betaC-t) z) (𝓝[>] 0) (𝓝 gammaLaw) := by
  apply weak_of_laplace (fun t => countProbability_nonneg (betaC-t) z)
    gammaLaw_nonneg gammaLaw_continuity
  intro s hs
  rw [gammaLaw_transform hs]
  refine (countLaw_transform_limit z hs).congr' ?_
  filter_upwards [CutoffRange.eventually] with t ht
  rw [countProbability_eq ht.subcritical.1 ht.subcritical.2.2]

/-- The two asserted limits of eq:gamma under the actual product of
the two marked component laws. -/
theorem intersections (z : Site) :
    Tendsto (fun t => countProbability (betaC-t) z) (𝓝[>] 0) (𝓝 gammaLaw) ∧
    Tendsto (fun t => 2*fullVisitBubble (betaC-t) *
      (∑' P, commonLaw (betaC-t) z P * (1/fullCount P))) (𝓝[>] 0) (𝓝 1) :=
  ⟨gamma_limit z,rooted_reciprocal_limit z⟩


end
end IsingLattice.PalmEstimate
