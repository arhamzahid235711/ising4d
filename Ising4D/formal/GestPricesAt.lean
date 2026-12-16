import Ising4D.formal.GestPrices

/-!
# The two costs before summing over incident edges

Orientation reversal is obtained by applying the same bound to the
ordered pair with the two inputs exchanged. The density of a small
cut is retained at the actual interpolation parameter.
-/

namespace IsingLattice.Gest
noncomputable section
open Filter Thermal Narrow
open scoped Classical Topology

def PricesAt (C t γ : ℝ) (hγ : 0 ≤ γ) (hs : Summable (G γ)) (S : Finset Site) : Prop :=
  ∀ p : S, p.val = 0 → ∀ a b : S, l1 a.val ≤ 1 → l1 b.val ≤ 1 →
    ∀ u ∈ Set.Icc (0:ℝ) γ,
      let W := Cylinder.palmWeights hγ hs 0
      let E := C * relative t * W.avg (early γ p u a b (radius 455 t) (radius 445 t)) +
        1 / (T t)^3
      W.avg (joint γ p u a b (radius 385 t) (radius 330 t)) ≤ E ∧
        W.avg (cross γ p u a b (radius 405 t) (radius 300 t) (radius 385 t) (radius 330 t)) ≤ E

end
end IsingLattice.Gest
