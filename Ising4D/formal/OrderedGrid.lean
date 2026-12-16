import Ising4D.formal.ChargeGrid

/-!
# The ordered mean charges of the actual Palm component

All annular mixing and point-terminal variation for the remote
charge are deduced from the one PriceGrid. A separate comparison
is required for the marked Palm component. Its tested sets are
the inner box and the full outer finite band, without thinning.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Depleted Loss
open scoped Classical

variable {β I ξ τ δ C : ℝ} {a : Site} {d r M R N L W D P n J : ℕ}

theorem priced_mean (hβ : 0 ≤ β) (hs : Summable (G β)) (d r : ℕ) (τ : ℝ) :
    priceMean β (priced β d τ) r = w β d r + τ := by
  let A := Cylinder.palmWeights hβ hs 0
  have h (P : Finset Site) : |localPrice (U β d) r P| ≤ 16*β := by
    unfold localPrice
    rw [abs_of_nonneg (U_bounds hβ hs _ _).1]
    exact (U_bounds hβ hs _ _).2
  have he := A.avg_add h (g := fun _ => τ) (N := |τ|) (fun _ => le_rfl)
  rw [A.avg_const] at he
  exact he

theorem PriceGrid.budget_nonneg (g : PriceGrid β d r M τ ξ) : 0 ≤ τ := by
  have hβ := g.start.temperature.1
  have hg := gap_nonneg g.localGap
  have hr : 0 ≤ rootCost g.β₀ :=
    sum_nonneg (fun _ _ => inv_nonneg.mpr (G_nonneg g.base.le _))
  have hρ := g.costs.row.trans g.costs.row_bound
  refine le_trans ?_ g.budget
  unfold trialError remoteError
  positivity

/-- Explicit error around any comparison price q and bubble b.
Z separates the two pole neighbourhoods from the distant region. N is
the final cutoff before the crude tail. -/
def gridError (β I τ ξ C δ : ℝ) (d r L R Z P N W D n : ℕ) (q b : ℝ) : ℝ :=
  |w β d r + τ - q| * |infiniteBubble β - b| +
    (w β d r + τ) * (|bubble (G β) R - b| + 2*(bubble (G β) Z - bubble (G β) R) +
      2*(250*I^2*(2*(L : ℝ)+1)/Z)) +
    scoreError β (16*β+τ) C δ (discardCost β I ξ R P N W r D n)

theorem PriceGrid.upper_ordered (g : PriceGrid β d r M τ ξ) (hs : Summable (G β))
    (hir : InfraredMajorant β I) (hR : M ≤ R)
    (hp : 0 < P) (ha : R+P < maxRadius a) (hd : 0 < D) (hr : r ≤ W)
    (hl : L + D ≤ W) (ha' : a ∈ box L)
    (hN : 0 < N) (hn : N ≤ 2^n) (hR' : R ≤ J) (hJ : W+r+L ≤ J)
    (hC : 0 < C)
    (hm : (Cylinder.palmWeights g.start.temperature.1 hs 0).Split (fun K => box r ∩ K)
      (fun K => radialBand R N ∩ K) δ) (q b : ℝ) :
    let err := gridError β I τ ξ C δ d r L R J P N W D n q b
    let p := q * (infiniteBubble β - b)
    mean (palmLaw β 0) (first β 0 a) ≤ p + err ∧
    mean (palmLaw β 0) (last β 0 a) ≤ p + err ∧
    mean (palmLaw β 0) (omission β 0 a ↑(box (W+r))) ≤ err := by
  have hβ := g.base.trans_le g.warm
  have hτ := g.budget_nonneg
  have hu := ordered_upper hβ.le hs hir hR' (by omega) hJ (by positivity) hC
    (priced_bounds hβ.le hs d hτ) hm (g.retained hs hir hR hp ha hd hr hl ha' hN hn) q b
  dsimp only [upperError] at hu
  rw [priced_mean hβ.le hs] at hu
  exact hu

end
end IsingLattice.Charges
