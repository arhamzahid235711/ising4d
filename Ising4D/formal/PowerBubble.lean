import Ising4D.formal.TwoCaps
import Ising4D.formal.SpectralBubble

/-!
# From finite-cut estimates to the bubble coefficient

An early, one-sided comparison suffices for both the cosine
evolution and the singular derivative of the bubble. The second
cut still enters the convergence of the spatial moment. The
hypotheses below are not discharged by this reduction.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Endpoint Thermal FreeEndpoint
open scoped Topology Real

variable {I K D M : ℝ}

theorem bubble_of_early (hir : InfraredMajorant betaC I) (hD : 0 < D)
    (hM : 0 ≤ M) (hm : Match D M) (hK : 0 ≤ K) (h : EarlyEstimate K) :
    Rate bubbleRatio (bubbleCoeff D) (1/80) := by
  have hs := ((h.slope hK hir).weaken (by norm_num : (1:ℝ)/80 ≤ 1/4)).add
    (product_rate hir hD hM hm)
  apply rate_of_slope hir (by norm_num) (by norm_num)
  simpa only [sub_add_cancel,zero_add] using hs

theorem power_bubble (i : Fin 4) (h : PowerCuts i I K) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
      0 < bubbleCoeff D ∧ Rate bubbleRatio (bubbleCoeff D) (1/80) := by
  have he := early_of_cuts i h
  obtain ⟨D,M,hD,hM,hd,hm⟩ := match_of_cuts i h (by positivity) (he.cosine (abs_nonneg K))
  exact ⟨D,hD,hd,bubbleCoeff_pos hD,bubble_of_early h.critical hD hM hm (abs_nonneg K) he⟩

/-- Rate form of the original susceptibility law, conditional on the
cut estimates and the positive disconnection amplitude in bubble time.
The latter concerns the infimum over the actual local events. -/
theorem quantitative_main_of_power {e : Site} (he : l1 e = 1) (i : Fin 4)
    (h : PowerCuts i I K) {Q δ : ℝ} (hQ : 0 < Q) (hδ : 0 < δ)
    (hq : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t in 𝓝[>] 0,
      |qInfinity (betaC-t) e * B t ^ ((1 : ℝ)/3) - Q| ≤ L * B t ^ (-δ)) :
    ∃ D, let A := amplitude (bubbleCoeff D) Q
         let r := min (1/2) (min δ (min (1/80) 1))
         0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
           Rate bubbleRatio (bubbleCoeff D) (1/80) ∧
           MainLaw ∧ 0 < A ∧ 0 < r ∧
           Rate (fun t => deriv thermalInverse t * T t ^ ((1 : ℝ)/3)) A⁻¹ r ∧
           Rate scaledChi A r ∧ Rate scaledLength (Real.sqrt (D*A/2)) r := by
  obtain ⟨D,hD,hd,hb,hB⟩ := power_bubble i h
  exact ⟨D,hD,hd,hB,quantitative_main_of_rates ordered_nonempty i hb hQ hD hδ (by norm_num)
    (by norm_num) hB (fixed_bubble_rate he hq) hd⟩

end
end IsingLattice.Spectral
