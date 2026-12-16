import Ising4D.formal.WindowStep
import Ising4D.formal.RelativeRates

/-!
# A reduction to three actual marked comparisons

The price deficit, the early ordinary price and the integrated exterior
comparison suffice for the three relative errors in the main theorem.
All signs, amplitudes, functions and error exponents appear explicitly.
This is a conditional theorem until the three inputs have proofs.
-/

namespace IsingLattice
noncomputable section
open Real Filter Thermal Thermal.Physical FreeEndpoint Endpoint Spectral
open scoped Topology

theorem main_of_prices (hp : WarmPrice) (hd : SignedPrice) (ho : OuterPrice) :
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
        (fun t => √(D*A/2)*t^(-(1:ℝ)/2)*(log (1/t))^((1:ℝ)/6)) (1/80) := by
  obtain ⟨K,hcuts⟩ := hd.cuts hp (show (0:Fin 4) ≠ 1 by decide)
  obtain ⟨D,Q,hD,hQ,hA,hd',hb,hq,hg,hm,hF,hχ,hξ⟩ :=
    main_of_comparisons hcuts (comparisons_of_prices hp hd ho)
  have he : (0:ℝ) < 1/80 := by norm_num
  exact ⟨D,Q,hD,hQ,hA,hd',hb,hq,hg,hm,critical_derivative_eventually hm.1,
    hF.inverse_derivative he hA,hχ.susceptibility he hA,hξ.length he hD hA⟩

theorem susceptibility_of_prices (hp : WarmPrice) (hd : SignedPrice) (ho : OuterPrice) :
    ∃ A : ℝ, 0 < A ∧ Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun t : ℝ => chi (betaC-t)) (fun t => A*t⁻¹*(Real.log (1/t))^((1:ℝ)/3)) := by
  obtain ⟨D,Q,_,_,hA,_,_,_,_,_,_,_,hχ,_⟩ := main_of_prices hp hd ho
  exact ⟨_,hA,hχ.equivalent⟩

end
end IsingLattice
