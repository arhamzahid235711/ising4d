import Ising4D.formal.CommonShift
import Ising4D.formal.ContactIntegral
import Ising4D.formal.ChargeIntegral
import Ising4D.formal.AnnulusRate
import Ising4D.formal.LatticeOrder

/-!
# Local price at an arbitrary lattice mark

Both held rows and both contact rows use the same infinite-volume
normalisation. The prefix uses the order from the finite endpoint
decomposition. The cluster is the entire component at the mark.
Only the list of holes passed to the local cost is truncated.
-/

namespace IsingLattice.Charges
noncomputable section
open Finset IsingCurrent
open scoped Classical FreeEndpoint

attribute [local instance 2000] siteOrder

def beforeMark (S : Finset Site) (z : S) (r : ℕ) (P : Set S) : Set S :=
  {u | u ∈ Ordered.prior P.toFinset z ∧ radiusAt S z.val u ≤ r}

def localMark (β : ℝ) (S : Finset Site) (z : S) (d r : ℕ) (P : Set S) : ℝ :=
  Price.localCost (spinGraph S) β z (beforeMark S z r P) (palmWeight S β)
    (palmWeight S β) (radiusAt S z.val) d

def markPrice (β : ℝ) (S : Finset Site) (z : S) (d r : ℕ) : ℝ :=
  ∑ P : Set S, markedVolume S β z P * localMark β S z d r P

theorem beforeMark_self (S : Finset Site) (z : S) (r : ℕ) (P : Set S) :
    z ∉ beforeMark S z r P := by
  intro h
  have hlt := (Finset.mem_filter.mp h.1).2
  exact @lt_irrefl S (FreeEndpoint.lexOrder S).toPreorder z hlt

end
end IsingLattice.Charges
