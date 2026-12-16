import Ising4D.formal.GestPrices

/-!
# One ordered-edge input for a narrow step

The cost of a local disconnection, less the old mass after all earlier
holes have been deleted, is paid for by the smaller local price at
the very same incident interpolation parameter.
-/

namespace IsingLattice.Narrow
noncomputable section
open Depleted
open scoped Classical

def FullAt (γ θ η : ℝ) (hγ : 0 ≤ γ) (hs : Summable (G γ)) (d r D R : ℕ)
    (S : Finset Site) : Prop :=
  ∀ p : S, p.val = 0 → ∀ a b : S, l1 a.val ≤ 1 → l1 b.val ≤ 1 → ∀ u ∈ Set.Icc (0:ℝ) γ,
    let W := Cylinder.palmWeights hγ hs 0
    W.avg (Gest.early γ p u a b d r) -
      W.avg (fun P => Gest.oldTerm γ p (pullback S (Gest.inner r P))
        (pullback S (Gest.far r P)) u a b) ≤ θ * W.avg (Gest.early γ p u a b D R) + η

end
end IsingLattice.Narrow
