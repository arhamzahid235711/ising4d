import Ising4D.formal.RateRaw
import Ising4D.formal.SquarePrice

/-!
# The matching total and coefficient three in one physical window

The hypotheses remaining in the theorem are the upper estimate on the
weighted price and the signed local-to-global deficit at three translated
pairs of poles. The six ordinary squares, the signed order comparisons
and the conversion of their errors use the actual lattice quantities.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Charges Narrow PalmEstimate Finset Depleted Loss
open scoped Topology Classical

variable {t s K H ε δ : ℝ} {a b : Site}

structure PriceResponse (C t s : ℝ) (a b : Site) : Prop where
  thermal : |freeInteraction (betaC-s) a b ∅ - windowLoss t s| ≤ C * budget t s
  quartic : |survivor t s a b - (1 - 3*windowLoss t s)| ≤ C * budget t s

def responseConstant (K H : ℝ) := 4*upperConstant K + 5*lowerConstant K + 2 + H

theorem responseConstant_nonneg (hK : 0 ≤ K) (hH : 0 ≤ H) : 0 ≤ responseConstant K H := by
  have := markSlack_pos
  have := critical_point_bounds.1
  unfold responseConstant upperConstant lowerConstant scoreConstant
  positivity

theorem RawPrice.close (q : RawPrice t s a b ε δ)
    (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hu : ε ≤ upperConstant K * budget t s) (hl : δ ≤ lowerConstant K * budget t s)
    (h₁ : G (betaC-s) a ≤ budget t s) (h₂ : G (betaC-s) b ≤ budget t s)
    (h₃ : G (betaC-s) (a-b) ≤ budget t s)
    (hc : totalAt s a b + 3*secondAt s a 0 + 3*secondAt s b 0 ≤ H * budget t s)
    (hs : secondAt s a b ≤ H * budget t s) :
    PriceResponse (responseConstant K H) t s a b := by
  have hb : 0 ≤ budget t s := by unfold budget; positivity
  have hn : 0 ≤ upperConstant K * budget t s := by
    have := critical_point_bounds.1
    unfold upperConstant scoreConstant
    positivity
  have hm : 0 ≤ lowerConstant K * budget t s := by
    have := markSlack_pos
    unfold lowerConstant
    positivity
  have hp := mul_nonneg hH hb
  constructor
  · rw [abs_le,responseConstant]
    constructor <;> linarith only [hn,hm,hb,hp,q.lo,q.hi,hu,hl,h₃,hs]
  rw [abs_le,responseConstant]
  constructor <;> linarith only [hn,hm,hb,hp,q.survive_lo,q.survive_hi,hu,hl,h₁,h₂,h₃,hc,hs]

theorem price_response (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ a b : Site, Separated t a b →
      windowPrice t s ≤ K / B t →
      (∀ z ∈ ({a,b,a-b} : Finset Site), WindowRemainder K t s z 0) →
      PriceResponse C t s a b := by
  obtain ⟨A,hA,hp⟩ := path_scales
  obtain ⟨H,hH,hq⟩ := six_price
  refine ⟨responseConstant K H,responseConstant_nonneg hK hH,?_⟩
  filter_upwards [price_time,price_region,rate_grid,upper_price hK hA.le,
    lower_price hK,lower_marks hK,pole_small,hq,
    radius_bounds (by norm_num : (0:ℝ)<385),
    gap_scale (by norm_num : (0:ℝ)<360) (by norm_num : (360:ℝ)<363)]
    with t ht hr hg hu hl hm he hv hn hd s hs a b ha hw hw'
  obtain ⟨g⟩ := hg s hs
  have h := hr s hs
  have hn' := hn.1
  have h' := h.inner
  have hp' := hp (radius 385 t) (radius 375 t) (by omega) (by omega)
  have hi := g.raw h (ht s hs) hK hA.le ha hp' hd
    (fun z hz => hm s hs _ _ (hw' z hz))
  have hcost (z : Site) (hz : z ∈ ({a,b,a-b} : Finset Site)) :=
    (he s hs z (ha z hz).1).trans (budget_majorant t s)
  have hx := hv s hs a b ha
  exact hi.close hK hH (hu s hs g hw) (hl s hs hw)
    (hcost a (by simp)) (hcost b (by simp)) (hcost (a-b) (by simp)) hx.1 hx.2

end
end IsingLattice.Thermal.Physical
