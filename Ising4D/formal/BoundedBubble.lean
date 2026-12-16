import Ising4D.formal.BoundedCuts
import Ising4D.formal.PowerBubble

/-!
# A conditional thermal theorem using bounded comparisons only

The critical spin infrared bound, moment bootstrap, cubic integral,
conversion of the bubble clock and thermal integration are discharged.
The geometric inputs grouped in BoundedCuts, the published DP13 input,
and the positive disconnection amplitude are still required.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Endpoint Thermal FreeEndpoint
open scoped Topology Real

variable {K b : ℝ} {n₀ : ℕ} {i : Fin 4}

theorem bounded_bubble (h : BoundedCuts i K) (h₀ : 1 ≤ n₀) (hb : 0 < b)
    (hd : DP13 n₀ b) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
      0 < bubbleCoeff D ∧ Rate bubbleRatio (bubbleCoeff D) (1/80) := by
  obtain ⟨D,A,hD,hA,hdr,ht⟩ := h.taylor h₀ hb hd
  have hm := uniform_match Sliding.infrared hD.le hA.le (by positivity) ht
    (h.early.cosine (abs_nonneg K))
  exact ⟨D,hD,hdr,bubbleCoeff_pos hD,
    bubble_of_early Sliding.infrared hD (by positivity) hm (abs_nonneg K) h.early⟩

theorem quantitative_main_of_bounded {e : Site} (he : l1 e = 1)
    (h : BoundedCuts i K) (h₀ : 1 ≤ n₀) (hb : 0 < b) (hd : DP13 n₀ b)
    {Q δ : ℝ} (hQ : 0 < Q) (hδ : 0 < δ)
    (hq : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t in 𝓝[>] 0,
      |qInfinity (betaC-t) e * B t ^ ((1 : ℝ)/3) - Q| ≤ L * B t ^ (-δ)) :
    ∃ D, let A := amplitude (bubbleCoeff D) Q
         let r := min (1/2) (min δ (min (1/80) 1))
         0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
           Rate bubbleRatio (bubbleCoeff D) (1/80) ∧
           MainLaw ∧ 0 < A ∧ 0 < r ∧
           Rate (fun t => deriv thermalInverse t * T t ^ ((1 : ℝ)/3)) A⁻¹ r ∧
           Rate scaledChi A r ∧ Rate scaledLength (Real.sqrt (D*A/2)) r := by
  obtain ⟨D,hD,hdr,hb',hB⟩ := bounded_bubble h h₀ hb hd
  exact ⟨D,hD,hdr,hB,quantitative_main_of_rates ordered_nonempty i hb' hQ hD hδ (by norm_num)
    (by norm_num) hB (fixed_bubble_rate he hq) hdr⟩

end
end IsingLattice.Spectral
