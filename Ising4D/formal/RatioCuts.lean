import Ising4D.formal.RatioCosts
import Ising4D.formal.BoundedBubble

/-!
# Conditional reduction with explicit window ratios

The genuinely probabilistic comparisons here are the three
single-current product tests, the early disconnection ratio and the
two complementary marked tests with a summed mass estimate. All
errors for paths, neutral crossings, unread labels, and powers in
the thermal conversion are then accounted for.
-/

namespace IsingLattice.FreeEndpoint
noncomputable section
open Filter Endpoint Thermal Spectral
open scoped Topology Real

variable {K b : ℝ} {n₀ : ℕ} {i : Fin 4}

/-- A sufficient bounded-test profile. All parameters in the
existential block can depend on t. K is fixed uniformly. -/
def RatioCuts (i : Fin 4) (K : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, ∃ (ε : ℝ) (W : Windows) (u v : Site),
    let β := betaC-t
    WindowRatios t W ∧ 1/T t ≤ ε ∧ ε ≤ K*T t^(-(99:ℝ)/100) ∧
    maxRadius u ≤ W.n ∧ maxRadius v ≤ W.n ∧ u i = v i ∧
    (∀ x, maxRadius x ≤ W.n → ProductsAt β (1/T t^36) W x) ∧
    (∀ e, l1 e = 1 → qR β e W.s ≤ (1+ε/2) * q β) ∧
    MarkedAt β u v (clipSquare i (level i t)) (ε/4) (ε^2/2)

theorem RatioCuts.bounded (h : RatioCuts i K) (h₀ : 1 ≤ n₀) (hb : 0 < b)
    (hd : DP13 n₀ b) : BoundedCuts i K := by
  obtain ⟨A,ha⟩ := hd.envelope_of_ir h₀ hb Sliding.infrared
  intro L hL
  filter_upwards [h,uniform_costs ha hL] with t hh hc
  obtain ⟨ε,W,u,v,hw,hε,hK,hu,hv,hiv,hp,hq,hm⟩ := hh
  obtain ⟨hcost,hpath⟩ := hc W hw ε hε
  exact ⟨ε,W,1/T t^36,1/T t^8,u,v,hcost,hpath,hK,hw.positive,hu,hv,hiv,hp,hq,
    accurate_first_of_windows W hw.positive hw.small le_rfl hp,hm⟩

theorem RatioCuts.bubble (h : RatioCuts i K) (h₀ : 1 ≤ n₀) (hb : 0 < b) (hd : DP13 n₀ b) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
      0 < bubbleCoeff D ∧ Rate bubbleRatio (bubbleCoeff D) (1/80) :=
  bounded_bubble (h.bounded h₀ hb hd) h₀ hb hd

theorem RatioCuts.quantitative_main {e : Site} (he : l1 e = 1)
    (h : RatioCuts i K) (h₀ : 1 ≤ n₀) (hb : 0 < b) (hd : DP13 n₀ b)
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
  quantitative_main_of_bounded he (h.bounded h₀ hb hd) h₀ hb hd hQ hδ hq

end
end IsingLattice.FreeEndpoint
