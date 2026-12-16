import Ising4D.formal.RetainedPrice

/-!
# Local reciprocal score for a displaced pin

The mark is paid only when visited by the generating component.
The coefficient for the other arm is the full shifted kernel.
-/

namespace IsingLattice.Charges.Removal

open IsingCurrent Price Ordered Finset
open scoped Classical
noncomputable section

variable {S : Finset Site} {γ : ℝ}

def leading (γ : ℝ) (y : Site) (m : ℕ) (V : Finset S) (P : Set S) : ℝ :=
  ∑ v ∈ V, pinKernel γ y v.val *
    if v ∈ P then singleInverse (markRef S γ v m) (P ∩ hitRegion S v.val m) else 0

theorem leading_nonneg (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (y : Site) (m : ℕ) (V : Finset S) (P : Set S) :
    0 ≤ leading γ y m V P := by
  refine sum_nonneg fun v _ => mul_nonneg (pinKernel_nonneg hγ _ _) ?_
  split
  · exact singleInverse_nonneg (Price.remote_nonneg _ _ _ _ _ _ (fun _ => hγ)
      (weight_nonneg_palm hγ hs) (weight_nonneg_palm hγ hs)) _
  · exact le_rfl

end
end IsingLattice.Charges.Removal
