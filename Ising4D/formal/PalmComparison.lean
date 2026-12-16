import Ising4D.formal.CJNAnnulus

/-!
# The homogeneous finite comparison used by the Palm law

There are no coupling reductions and the root is fixed at zero.
The common terminal weight uses the susceptibility of the infinite
graph. The test can be an arbitrary bounded joint function of the
inside and outside observations.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

variable {β δ : ℝ} {l N : ℕ} {D S : Finset Site}

def FullComparison (β : ℝ) (l N : ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ S : Finset Site in atTop, ∀ a : S, a.val = 0 →
    ∀ Ψ : Counts (bonds S) → Counts (bonds S) → ℝ,
      PairObserves (insideCut S 0 l) (outsideCut S 0 N) Ψ →
      (∀ n m, |Ψ n m| ≤ 1) →
      |terminalObserve (spinGraph S) (fun _ => β) ∅ a (fun _ => (chi β)⁻¹)
        (fun _ n => Ψ n n) -
        terminalObserve (spinGraph S) (fun _ => β) ∅ a (fun _ => (chi β)⁻¹)
          (fun _ n => terminalObserve (spinGraph S) (fun _ => β) ∅ a (fun _ => (chi β)⁻¹)
            (fun _ m => Ψ n m))| ≤ δ

end
end IsingLattice.Cylinder
