import Ising4D.formal.OrderedMatch
import Ising4D.formal.InteractionLower
import Ising4D.formal.GridComparison
import Ising4D.formal.PalmObserved
import Ising4D.formal.PalmExtra

/-!
# A single numerical grid for the price of three

The same two annular series handle the remote point cost and the
Palm component comparison. Only the latter needs an inner detector
miss and an exterior excess estimate. The lower marked price is a
separate input. The ordered comparison uses neither an upper price
for the mutual interaction nor a test on the two terminal labels.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter Cylinder Depleted Loss
open scoped Classical

variable {β τ ξ I K C q α γ : ℝ} {d r M l R N P n L D W J s : ℕ}

def PriceGrid.palmError (g : PriceGrid β d r M τ ξ) (K : ℝ) (l R : ℕ) :=
  2*(121*g.Z^4*g.ρ) + 4*(K*pathProfile r g.m + gapError g.B g.C l R)

theorem PriceGrid.palm (g : PriceGrid β d r M τ ξ) (hs : Summable (G β))
    (hp : PathScales betaC g.B g.C K r g.m) (hK : 0 ≤ K)
    (hl : M < l) (he : GapScale betaC g.B g.C l R) (N : ℕ) :
    (palmWeights g.start.temperature.1 hs 0).Split (fun P => box r ∩ P)
      (fun P => radialBand R N ∩ P) (g.palmError K l R) := by
  have hβ := g.start.temperature.1
  have ht := g.start.temperature.2
  have hη : 0 ≤ g.η := (div_nonneg (div_nonneg gradientCost_pos.le g.start.positive.le)
    (Nat.cast_nonneg g.D)).trans g.costs.ratio
  have hw := UniformTerminal.constant hβ hs 0 (Grid.level g.D g.n g.k) g.weight hη
  have hc := (g.costs.comparison g.start g.finish g.middle g.tolerance hw hw).palm hβ
  have hi := PathScales_miss hp (Nat.le_of_succ_le g.localRoom) hβ hs ht
  have ho := GapScale_extra he hβ hs ht (R := radialBand R N)
    (fun _ hz => le_of_not_ge (fun u => (mem_sdiff.mp hz).2 (maxRadius_le.mp u)))
  have hn : 0 ≤ K * pathProfile r g.m := by unfold pathProfile; positivity
  intro f hf
  apply le_of_forall_pos_le_add
  intro ε hε
  have hk := transfer_outer hβ hs (gap_nonneg he) (show 0 < ε/4 by positivity) ho
  have hm := price_split hβ hs r g.m l (radialBand R N)
    (Eventually.of_forall (hc.armTV hβ hs hl)) (transfer_inner hβ hs hn hi) hk
  exact (hm f hf).trans_eq (by unfold PriceGrid.palmError; ring)

/-- The lower input has the original rate α per retained pole, plus
the relative price coefficient γ on the four shifted products. The
six ordinary hit squares remain on the right hand side. -/
theorem PriceGrid.three (g : PriceGrid β d r M τ ξ) (hs : Summable (G β))
    (hir : InfraredMajorant β I) (hp : PathScales betaC g.B g.C K r g.m) (hK : 0 ≤ K)
    (hl : M < l) (he : GapScale betaC g.B g.C l R) (hR : M ≤ R)
    (hD : 0 < D) (hr : r ≤ W) (hw : L+D ≤ W)
    (hR' : R ≤ J) (hJ : W+r+L ≤ J) (hsep : 4*L ≤ J) (hN : J ≤ N)
    (hC : 0 < C) (hq : 0 ≤ q) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (a b : Site) (x : ℝ)
    (ha : ∀ z ∈ ({a,b,a-b} : Finset Site), z ∈ box L ∧ MarkRegion ξ z 0 R P N n)
    (hlo : ∀ z ∈ ({a,b,a-b} : Finset Site), UniformLower β ξ q α γ z 0 R N s) :
    let ε := gridError β I τ ξ C (g.palmError K l R) d r L R J P N W D n q x
    let δ := lowerError β I ξ q α γ s R P N n L J x
    let p := q * (infiniteBubble β - x)
    let e := mean (palmLaw β 0) (fun T => freeApart β a b (retain 0 ↑(box (W+r)) T)) - (1 - 3*p)
    let A := ordinaryLaw β a
    let Y := ordinaryLaw β b
    let O := ordinaryLaw β 0
    (-(3*ε + (G β (a-b) + second A Y) / 2)) ≤ e ∧
      e ≤ 4*ε + 5*δ + G β a + G β b + total A Y O + 3*second A O + 3*second Y O := by
  have hm := g.palm hs hp hK hl he N
  refine signed_three g.start.temperature.1 hs a b ↑(box (W+r)) ?_ ?_
  · intro z hz
    obtain ⟨hz',hv⟩ := ha z hz
    exact g.upper_ordered hs hir hR hv.gap (by simpa only [sub_zero] using hv.apart)
      hD hr hw hz' hv.outer hv.cover hR' hJ hC hm q x
  · intro z hz
    obtain ⟨hz',hv⟩ := ha z hz
    exact hv.interaction_lower g.start.temperature hs hir (by rwa [sub_zero]) (by omega)
      hsep hN hq hα hγ (hlo z hz) x

end
end IsingLattice.Charges
