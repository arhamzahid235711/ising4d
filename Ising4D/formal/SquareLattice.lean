import Ising4D.formal.SquareInputs
import Ising4D.formal.LatticeLoss

/-!
# Lattice estimate for the square of a full-arm hit probability

R is the inner radius of the admissible mark region. The local test
sees m, the comparison ends at P, the exterior detector begins at d,
and the first-hit arm avoids the ball of radius D. All normalisers
come from the original lattice. No limiting rare event is conditioned.
-/

namespace IsingLattice.Charges

open IsingCurrent CurrentSwitch Price HitProduct HitSquare HitDetector Detector
open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {S : Finset Site} {β ξ I ε C : ℝ} {m P d D R N n : ℕ} {o x z : Site}

open Grid Loss

variable {b l : ℕ} {K : ℝ}

/-- The retained contribution, erroneous marks and discarded contribution. -/
def squareBudget (β I ξ C ε : ℝ) (d D R b N n : ℕ) :=
  2*(C*branchBudget β I R)^2 +
    2*(exteriorSq β R * (C * falseBudget I d D + 3*ε + closeBudget I D R) +
      badCost β I ξ R b N n)

theorem square_finite (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hξ : 0 < ξ) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hd : P < d) (hD : 2*d ≤ D) (hR : 2*D ≤ R)
    (c a : S) (h : MarkRegion ξ c.val a.val R b N n)
    (hi : ∀ v : S, admissible β ξ c.val a.val R N v.val →
      PinAt S β v.val c.val m P ε ∧ PinAt S β v.val a.val m P ε ∧ StarAt S β v.val m P ε ∧
      pairInverse (markRef S β v m) ≤ C) :
    second (finiteArm S β c.val) (finiteArm S β a.val) ≤ squareBudget β I ξ C ε d D R b N n := by
  have hI := zero_le_one.trans (hir.one_le hβ)
  have hu (v : S) : Row (spinGraph S) (fun _ => β) v (palmWeight S β) :=
    ⟨fun _ => hβ,weight_nonneg_palm hβ hs,palm_row_le S hβ hs v⟩
  rw [second_lift]
  refine HitProduct.square_bound hu c a (fun v => G β (v.val-c.val))
    (fun v => G β (v.val-a.val))
    (spin_corr_le S _ β (fun _ => hβ) hβ (fun _ => le_rfl) c)
    (spin_corr_le S _ β (fun _ => hβ) hβ (fun _ => le_rfl) a)
    hC (show 0 ≤ falseBudget I d D by unfold falseBudget; positivity)
    hε (show 0 ≤ closeBudget I D R by unfold closeBudget; positivity)
    (fun v => admissible β ξ c.val a.val R N v.val)
    (fun v => radiusAt S v.val) (show d ≤ D by omega) ?_ ?_
    (mul_nonneg hC (branchBudget_pos hβ hs hir R))
    (fun v => leaf_bound hβ hs hir h.inner hC c a v ξ N)
    (sum_retained (c:=c.val) (d:=a.val) (ξ:=ξ) (R:=R) (N:=N) hβ hs S)
    (h.sum_excluded hβ hs hir S)
  · intro v hv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hi v hv
    exact site_input hβ hξ hir hd hD c a v hv h₁ h₂ h₃ h₄
  · exact fun v hv => close_bound hβ hir (by omega) hR a v hv.far.2

theorem admissible_leg (h : eligible β ξ R N (x-z)) (hp : P ≤ R) :
    P ≤ maxRadius (x-z) :=
  hp.trans (lt_of_not_ge (fun hr => (mem_sdiff.mp h.1).2 (maxRadius_le.mp hr))).le

theorem admissible_in (h : eligible β ξ R N (x-z)) : z ∈ (box N).map (shift x) := by
  refine mem_map.mpr ⟨z-x,?_,sub_add_cancel _ _⟩
  rw [← maxRadius_le,maxRadius_symm,maxRadius_le]
  exact (mem_sdiff.mp h.1).1

/-- The finite comparison is uniform in the tested counts and arm
data. Its domain threshold need only be uniform on the finite set
of retained marks at this temperature. -/
theorem MarkRegion.second_bound {c a : Site} (h : MarkRegion ξ c a R b N n)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hξ : 0 < ξ) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hd : P < d) (hD : 2*d ≤ D) (hR : 2*D ≤ R)
    (hpin : PinFamily β m P ε ξ)
    (hstar : ∀ o, Comparison β o (fun _ => (chi β)⁻¹) m m P ε)
    (hi : ∀ V : Finset Site, ∀ᶠ S : Finset Site in atTop, ∀ v : S, v.val ∈ V →
      pairInverse (markRef S β v m) ≤ C) :
    second (ordinaryLaw β c) (ordinaryLaw β a) ≤ squareBudget β I ξ C ε d D R b N n := by
  let V := (box N).map (shift c)
  have hp : P ≤ R := by omega
  have he : ∀ᶠ S : Finset Site in atTop, ∀ z ∈ V, admissible β ξ c a R N z →
      PinAt S β z c m P ε ∧ PinAt S β z a m P ε ∧ StarAt S β z m P ε := by
    refine (eventually_all_finset V).mpr fun z _ => ?_
    by_cases hz : admissible β ξ c a R N z
    · filter_upwards [hpin z c (admissible_leg hz.1 hp) hz.1.2,
        hpin z a (admissible_leg hz.2 hp) hz.2.2,star_at hβ (hstar z)] with S hc ha hw _
      exact ⟨hc,ha,hw⟩
    · exact Eventually.of_forall fun _ h' => False.elim (hz h')
  apply le_of_tendsto (second_tendsto hβ hs c a)
  filter_upwards [he,hi V,eventually_ge_atTop ({c,a} : Finset Site)] with S hS hv hca
  let c' : S := ⟨c,hca (by simp)⟩
  let a' : S := ⟨a,hca (by simp)⟩
  refine square_finite (m:=m) hβ hs hir hξ hC hε hd hD hR c' a' h ?_
  intro v hv'
  have hV := admissible_in hv'.1
  obtain ⟨h₁,h₂,h₃⟩ := hS v.val hV hv'
  exact ⟨h₁,h₂,h₃,hv v hV⟩

/-- Local reciprocal bound including both lost paths and the error
for passing from a finite Palm volume to the actual lattice. -/
def squareInverse (β K ε : ℝ) (l m : ℕ) :=
  meanReciprocal β l + 2*(K*pathProfile l m) + ε

theorem MarkRegion.second_path {B H : ℝ} {c a : Site} (h : MarkRegion ξ c a R b N n)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (ht : β ≤ betaC) (hir : InfraredMajorant β I)
    (hξ : 0 < ξ) (hε : 0 < ε) (hd : P < d) (hD : 2*d ≤ D) (hR : 2*D ≤ R)
    (hpin : PinFamily β m P ε ξ)
    (hstar : ∀ o, Comparison β o (fun _ => (chi β)⁻¹) m m P ε)
    (hK : 0 ≤ K) (hp : PathScales betaC B H K l m) (hl : l ≤ m) :
    second (ordinaryLaw β c) (ordinaryLaw β a) ≤
      squareBudget β I ξ (squareInverse β K ε l m) ε d D R b N n := by
  have hpos : 0 ≤ squareInverse β K ε l m := by
    have := meanReciprocal_nonneg hβ l
    unfold squareInverse pathProfile
    positivity
  exact h.second_bound hβ hs hir hξ hpos hε.le hd hD hR hpin hstar
    (fun V => mark_inverse_eventually hp hK hl hβ hs ht V hε)

end
end IsingLattice.Charges
