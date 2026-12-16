import Ising4D.formal.GestOld
import Ising4D.formal.GestScale

/-!
# The three cost terms of the physical cut

The finite volume enters each strength and terminal mask through
pullback. The random component itself is distributed on the full
lattice. The extra deletion in joint is disjoint from the base holes.
-/

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent Charges Depleted PalmEstimate
open scoped Classical

variable {S : Finset Site}

def inner (r : ℕ) (P : Finset Site) : Set Site := earlier 0 P ∩ ↑(box r)
def far (R : ℕ) (P : Finset Site) : Set Site := retain 0 ↑(box R) P
def kept (r R : ℕ) (P : Finset Site) : Set Site := inner r P ∪ far R P
def middle (r R : ℕ) (P : Finset Site) : Set Site := earlier 0 P ∩ ↑(radialBand r R)

def strength (γ : ℝ) (p : S) (u : ℝ) (X : Set Site) :=
  eraseSites (spinGraph S) (pullback S X) (Price.incidentPath (spinGraph S) γ p u)

def mask (γ : ℝ) (a : S) (X : Set Site) :=
  terminalWeight (palmWeight S γ) (pullback S X) a

def early (γ : ℝ) (p : S) (u : ℝ) (a b : S) (d r : ℕ) (P : Finset Site) : ℝ :=
  Price.localJ (spinGraph S) (strength γ p u (inner r P))
    a b (mask γ a (inner r P)) (mask γ b (inner r P)) (spinRadius S) d

def joint (γ : ℝ) (p : S) (u : ℝ) (a b : S) (r R : ℕ) (P : Finset Site) : ℝ :=
  Price.sideLoss (spinGraph S) (strength γ p u (kept r R P))
    a b (mask γ a (kept r R P)) (mask γ b (kept r R P)) (pullback S (middle r R P))

def cross (γ : ℝ) (p : S) (u : ℝ) (a b : S) (l L r R : ℕ) (P : Finset Site) : ℝ :=
  Price.between (spinGraph S) (strength γ p u (kept r R P))
    a b (mask γ a (kept r R P)) (mask γ b (kept r R P))
    {z | spinRadius S z ≤ l} {z | l < spinRadius S z ∧ spinRadius S z ≤ L}

theorem kept_union (S : Finset Site) (r R : ℕ) (P : Finset Site) :
    pullback S (kept r R P) ∪ pullback S (middle r R P) = pullback S (earlier 0 P) := by
  ext z
  simp only [pullback,Set.mem_setOf_eq,kept,middle,far,inner,retain,radialBand,
    Set.mem_union,Set.mem_inter_iff,Set.mem_diff,Finset.mem_coe,Finset.mem_sdiff]
  tauto

theorem middle_subset (S : Finset Site) (r R : ℕ) (P : Finset Site) :
    ∀ z ∈ pullback S (middle r R P), r < spinRadius S z ∧ spinRadius S z ≤ R := by
  intro z hz
  obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hz.2
  exact ⟨lt_of_not_ge (fun h => hy (maxRadius_le.mp h)),maxRadius_le.mpr hx⟩

theorem strength_nonneg {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (p : S) (X : Set Site) :
    ∀ e, 0 ≤ strength γ p u X e :=
  eraseSites_nonneg _ _ _ (Price.incidentPath_nonneg _ _ _ hγ hu)

theorem strength_le {γ u : ℝ} (hγ : 0 ≤ γ) (hu : u ≤ γ) (p : S) (X : Set Site) :
    ∀ e, strength γ p u X e ≤ γ := by
  intro e
  unfold strength eraseSites eraseBonds replaceOn Price.incidentPath
  split
  · exact hγ
  split
  · exact hu
  · exact le_rfl

theorem mask_rule {γ : ℝ} (hγ : 0 ≤ γ) (hs : Summable (G γ)) (a : S) (X : Set Site) :
    PalmRule S γ (mask γ a X) := (PalmRule.full S hγ hs).mask _ _

end
end IsingLattice.Gest
