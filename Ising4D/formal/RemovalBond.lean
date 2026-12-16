import Ising4D.formal.RemovalSum
import Ising4D.formal.GestOld
import Ising4D.formal.PinIntegrate

/-!
# Restoring all exterior holes at one charge

For each finite component the price first adds exactly the omitted
holes. Enlarge that set only in the two nonnegative side costs. Their
separate bounds use the same leading test and the same price on the
earlier graph. The two assignments at an incident bond are then
integrated over its full coupling range.
-/

namespace IsingLattice.Charges.Removal

noncomputable section
open Finset Narrow Thermal IsingCurrent Price
open scoped Classical FreeEndpoint
attribute [local instance 2000] siteOrder

variable {S : Finset Site} {t s u K : ℝ} {z y a b : S}

theorem omitted_subset (hz : z.val = 0) (r : ℕ) (P : Set S) :
    allEarlier z P \ beforeMark S z r P ⊆ exterior r P := by
  intro v hv
  refine ⟨Set.mem_toFinset.mp (mem_filter.mp hv.1).1,?_⟩
  have hr : ¬ radiusAt S z.val v ≤ r := fun h => hv.2 ⟨hv.1,h⟩
  rw [radiusAt,hz,sub_zero] at hr
  exact lt_of_not_ge hr

theorem omitted_union (z : S) (r : ℕ) (P : Set S) :
    beforeMark S z r P ∪ (allEarlier z P \ beforeMark S z r P) = allEarlier z P := by
  ext v
  by_cases hv : v ∈ beforeMark S z r P
  · exact iff_of_true (Or.inl hv) hv.1
  exact ⟨fun h => h.elim (fun h' => (hv h').elim) (fun h' => h'.1),
    fun h => Or.inr ⟨h,hv⟩⟩

theorem Frame.bond (h : Frame t s K z y) (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1)
    (hu : u ∈ Set.Icc 0 (betaC-s)) (x : Site) (P : Set S) :
    let γ := betaC-s
    let j := incidentPath (spinGraph S) γ z u
    apart (spinGraph S) j a b (atPin γ z y) (palmWeight S γ) (beforeMark S z (radius 385 t) P) -
      apart (spinGraph S) j a b (atPin γ z y) (palmWeight S γ) (allEarlier z P) ≤
    2 * rootCost (betaC/2) * source t s x y.val P *
      nearby (spinGraph S) (beforeMark S z (radius 425 t) P) j a b
        (palmWeight S γ) (palmWeight S γ) (radiusAt S z.val) (radius 430 t) +
    2 * residue t s x y.val P := by
  intro γ j
  let F := beforeMark S z (radius 385 t) P
  let D := allEarlier z P \ F
  have hγ := h.site.scale.lower
  have hs := h.scale.cut.subcritical.2.2
  have hj := incidentStrength_nonneg hγ hu.1 z F
  have h₁ := terminalWeight_nonneg (atPin_nonneg hγ z y) F a
  have h₂ := terminalWeight_nonneg (weight_nonneg_palm (S:=S) hγ hs) F b
  have hd : D ⊆ exterior (radius 385 t) P := omitted_subset h.centre _ P
  have hp := addcost (spinGraph S) (eraseSites (spinGraph S) F j) a b _ _ D hj h₁ h₂
  rw [apart_union,apart_union,Set.union_empty,omitted_union] at hp
  have hu₁ := (sideLoss_mono _ _ a b _ _ hj h₁ h₂ hd).trans (h.sum ha hb hu x true P)
  have hu₂ := (sideLoss_mono _ _ b a _ _ hj h₂ h₁ hd).trans (h.sum hb ha hu x false P)
  refine (hp.trans (add_le_add hu₁ hu₂)).trans_eq ?_
  rw [earlyPinPrice,earlyPinPrice,beforeMark_cut z P h.site.fewer,
    nearby_flip _ _ z b a]
  unfold j γ
  ring

theorem Frame.cost (h : Frame t s K z y) (x : Site) (P : Set S) :
    let γ := betaC-s
    pinMiddle γ z y (radius 385 t) P - pinGlobal γ z y P ≤
    2 * rootCost (betaC/2) *
      (localMark γ S z (radius 430 t) (radius 425 t) P * source t s x y.val P) +
    γ * 32 * residue t s x y.val P := by
  intro γ
  have he := pin_middle_price h.site.scale.lower h.centre y
    (beforeMark S z (radius 385 t) P) (allEarlier z P) (beforeMark S z (radius 425 t) P)
    (radius 430 t) (2 * rootCost (betaC/2) * source t s x y.val P)
    (2 * residue t s x y.val P) (mul_nonneg zero_le_two (h.residue_nonneg x P))
    (fun _ _ ha hb _ hu => h.bond ha hb hu x P)
  exact he.trans_eq (by unfold localMark γ; ring)

end
end IsingLattice.Charges.Removal
