import Ising4D.formal.PhysicalRates
import Ising4D.formal.LatticeBubble

/-!
# Main result conditional on two explicit families of estimates

No asymptotic equivalents are assumed. The outstanding estimates are
the bounded cut comparisons and the one- and three-loss comparisons
between nearby temperatures. See RatioCuts and Physical.Step for their
quantifiers. In particular neither the bubble slope nor positivity
of the thermal amplitude is an extra hypothesis here.
-/

namespace IsingLattice
noncomputable section
open Filter Thermal FreeEndpoint Endpoint Spectral
open scoped Topology

/-- A single choice of D and Q applies to every conclusion. -/
theorem main_of_comparisons {i : Fin 4} {K : ℝ}
    (hcut : RatioCuts i K) (hstep : Physical.Comparisons) :
    ∃ D Q : ℝ, let A := amplitude (bubbleCoeff D) Q
      0 < D ∧ 0 < Q ∧ 0 < A ∧
      Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
      Rate bubbleRatio (bubbleCoeff D) (1/80) ∧
      BubbleRate Q (1/4) ∧
      (∃ L : ℝ, 0 < L ∧ ∀ᶠ t in 𝓝[>] 0,
        |B t*g (betaC-t)-1/3| ≤ L * (B t)^(-(1:ℝ)/4)) ∧
      MainLaw ∧
      Rate (fun t => deriv thermalInverse t * T t ^ ((1 : ℝ)/3)) A⁻¹ (1/80) ∧
      Rate scaledChi A (1/80) ∧ Rate scaledLength (Real.sqrt (D*A/2)) (1/80) := by
  obtain ⟨D,hD,hd,hb,hB⟩ := hcut.lattice_bubble
  obtain ⟨Q,L,M,hQ,hL,hM,hr⟩ :=
    Physical.rates hb (hB.tendsto (by norm_num)) hstep
  have hq : BubbleRate Q (1/4) := by
    refine ⟨M,hM.le,?_⟩
    filter_upwards [hr] with t ht
    simpa only [neg_div] using ht.2
  have ha := quantitative_main_of_rates ordered_nonempty i hb hQ hD
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 1/80)
    (by norm_num : (0:ℝ) < 1/2) hB hq hd
  have he : min ((1:ℝ)/2) (min (1/4) (min (1/80) 1)) = 1/80 := by norm_num
  dsimp only at ha
  rw [he] at ha
  exact ⟨D,Q,hD,hQ,ha.2.1,hd,hB,hq,⟨L,hL,hr.mono fun _ h => h.1⟩,ha.1,ha.2.2.2⟩

end
end IsingLattice
