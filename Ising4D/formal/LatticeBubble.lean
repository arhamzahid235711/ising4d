import Ising4D.formal.RatioCuts
import Ising4D.formal.DPLattice

/-!
# Spectral and thermal reductions on the unit lattice

The lattice lower bound at the sharp length, the infrared estimate,
the moment inputs and all deterministic window costs are discharged.
The bounded comparisons remain hypotheses. The thermal result additionally
requires the claimed disconnection amplitude in bubble time.
-/

namespace IsingLattice.FreeEndpoint
noncomputable section
open Filter Endpoint Thermal Spectral
open scoped Topology Real

variable {K : ℝ} {i : Fin 4}

theorem RatioCuts.lattice_bubble (h : RatioCuts i K) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
      0 < bubbleCoeff D ∧ Rate bubbleRatio (bubbleCoeff D) (1/80) :=
  h.bubble dpStart_pos dpConstant_pos dp_lattice

theorem RatioCuts.lattice_main {e : Site} (he : l1 e = 1)
    (h : RatioCuts i K)
    {Q δ : ℝ} (hQ : 0 < Q) (hδ : 0 < δ)
    (hq : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t in 𝓝[>] 0,
      |qInfinity (betaC-t) e * B t ^ ((1 : ℝ)/3) - Q| ≤ L * B t ^ (-δ)) :
    ∃ D, let A := amplitude (bubbleCoeff D) Q
         let r := min (1/2) (min δ (min (1/80) 1))
         0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
           Rate bubbleRatio (bubbleCoeff D) (1/80) ∧
           MainLaw ∧ 0 < A ∧ 0 < r ∧
           Rate (fun t => deriv thermalInverse t * T t ^ ((1 : ℝ)/3)) A⁻¹ r ∧
           Rate scaledChi A r ∧ Rate scaledLength (Real.sqrt (D*A/2)) r :=
  h.quantitative_main he dpStart_pos dpConstant_pos dp_lattice hQ hδ hq

end
end IsingLattice.FreeEndpoint
