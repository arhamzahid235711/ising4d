import Ising4D.formal.GestAllowance
import Ising4D.formal.PriceWindowActual
import Ising4D.formal.WindowW

/-!
# The integrated quartic comparison on the physical window

The price bounds and the warmer-scale upper bound are available uniformly
over the colder parameter. The event in the exterior keeps its actual
deletions and the original full-lattice terminal normalisation.
-/

namespace IsingLattice.Gest
noncomputable section
open Filter Thermal Narrow Real
open Thermal.Physical
open scoped Classical Topology

theorem g_precise :
    ∃ K:ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))),
      ∀ᶠ S : Finset Site in atTop, ∀ a b : S, maxRadius a.val ≤ radius 350 t →
      maxRadius b.val ≤ radius 350 t →
      let γ := betaC-s
      |g γ - Charges.w γ (radius 395 t) (radius 385 t) *
        (Cylinder.palmWeights hγ hs 0).avg (farTest t γ a b)| ≤ K*relative t / B t :=
  g_precise_of_prices gest_prices window_w455

theorem g_exterior :
    ∃ K:ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))),
      ∀ᶠ S : Finset Site in atTop, ∀ a b : S, maxRadius a.val ≤ radius 350 t →
      maxRadius b.val ≤ radius 350 t →
      let γ := betaC-s
      |g γ - Charges.w γ (radius 395 t) (radius 385 t) *
        (Cylinder.palmWeights hγ hs 0).avg (fun Q =>
          exterior S γ (Charges.retain 0 ↑(box (radius 330 t)) Q) a b (wall t))| ≤
          K*(√(B t))⁻¹ / B t :=
  g_exterior_of_prices gest_prices window_w455

end
end IsingLattice.Gest
