import Ising4D.formal.WindowInputs
import Ising4D.formal.WindowRemainder

/-!
# Zero-field susceptibility at the nearest-neighbour threshold on ℤ⁴

The functions here are those of the unit-coupling spin model. The
two-point function is the directed free-boundary limit. The threshold
uses the plus-boundary magnetisation. All denominators in the current
estimates refer to this same infinite-volume free susceptibility.
-/

namespace IsingLattice
noncomputable section
open Real Filter Thermal Thermal.Physical FreeEndpoint Endpoint Spectral
open scoped Topology

theorem signed_price : SignedPrice := actual_remainder

theorem physical_comparisons : Comparisons :=
  comparisons_of_prices warm_price signed_price outer_price

theorem physical_cuts : ∃ K, RatioCuts 0 K :=
  signed_price.cuts warm_price (show (0:Fin 4) ≠ 1 by decide)

/-- A single pair of positive constants determines all three amplitudes. -/
theorem main :
    ∃ D Q : ℝ, let b := 1 / (4*π^2*D^2)
               let A := b ^ ((1:ℝ)/3) / (8*Q)
      0 < D ∧ 0 < Q ∧ 0 < A ∧
      Rate (fun t => spatialD 0 (betaC-t)) D (1/2) ∧
      Rate bubbleRatio b (1/80) ∧
      BubbleRate Q (1/4) ∧
      (∃ L : ℝ, 0 < L ∧ ∀ᶠ t in 𝓝[>] 0,
        |B t*g (betaC-t)-1/3| ≤ L * (B t)^(-(1:ℝ)/4)) ∧
      MainLaw ∧
      (∀ᶠ t in 𝓝[>] 0, HasDerivAt (fun x => (chi (betaC-x))⁻¹) (8*q (betaC-t)) t) ∧
      RelativeRate (deriv (fun t => (chi (betaC-t))⁻¹))
        (fun t => A⁻¹ * (log (1/t))^(-(1:ℝ)/3)) (1/80) ∧
      RelativeRate (fun t => chi (betaC-t))
        (fun t => A*t⁻¹*(log (1/t))^((1:ℝ)/3)) (1/80) ∧
      RelativeRate (fun t => secondMomentLength (betaC-t))
        (fun t => √(D*A/2)*t^(-(1:ℝ)/2)*(log (1/t))^((1:ℝ)/6)) (1/80) :=
  main_of_prices warm_price signed_price outer_price

/-- Susceptibility in the conventional asymptotic-equivalence notation. -/
theorem susceptibility_asymptotic :
    ∃ A : ℝ, 0 < A ∧ Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun t : ℝ => chi (betaC-t)) (fun t => A*t⁻¹*(Real.log (1/t))^((1:ℝ)/3)) :=
  susceptibility_of_prices warm_price signed_price outer_price

theorem main_law : MainLaw := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_,_,_,_⟩ := main
  exact h

end
end IsingLattice
