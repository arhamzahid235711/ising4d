import Ising4D.formal.Main

/-!
Inspect the precise conclusions and three former comparison premises.
The example fixes both the topology and the normalisation of the target.
-/
open Filter IsingLattice
open scoped Topology

#check @IsingLattice.main
#check @IsingLattice.susceptibility_asymptotic
#print IsingLattice.susceptibility_asymptotic
#print IsingLattice.MainLaw
#print IsingLattice.Thermal.RelativeRate
#print IsingLattice.Thermal.Physical.WarmPrice
#print IsingLattice.Thermal.Physical.SignedPrice
#print IsingLattice.Thermal.Physical.OuterPrice
#print axioms IsingLattice.main
#print axioms IsingLattice.susceptibility_asymptotic
#print axioms IsingLattice.main_law
#print axioms IsingLattice.Thermal.Physical.warm_price
#print axioms IsingLattice.signed_price
#print axioms IsingLattice.Thermal.Physical.outer_price
#print axioms IsingLattice.physical_comparisons
#print axioms IsingLattice.physical_cuts

example : ∃ A : ℝ, 0 < A ∧
    Tendsto (fun t : ℝ =>
      (∑' x : IsingLattice.Site, IsingLattice.freeCorr (IsingLattice.betaC-t)
        (IsingCurrent.pair 0 x)) /
      (A * t⁻¹ * (Real.log (1/t))^((1:ℝ)/3))) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨A,hA,he⟩ := IsingLattice.susceptibility_asymptotic
  refine ⟨A,hA,?_⟩
  have hv : ∀ᶠ t in 𝓝[>] 0, A * t⁻¹ * (Real.log (1/t))^((1:ℝ)/3) ≠ 0 := by
    filter_upwards [IsingLattice.PalmEstimate.CutoffRange.eventually] with t ht
    have hp := ht.1
    have hlog : 0 < Real.log (1/t) := ht.pos
    positivity
  exact (Asymptotics.isEquivalent_iff_tendsto_one hv).mp he
