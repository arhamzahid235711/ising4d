import Ising4D.formal.PinTransport
import Ising4D.formal.MarkLimit

/-!
# Translating the entire pinned defect

The translated finite volume keeps the same order of the holes,
incident couplings, detector, first-pair law and both fixed labels.
The global charge identity avoids a change in the thermodynamic
normalization.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent CurrentSwitch Price Detector ConnectedHit Finset Ordered
open scoped Classical FreeEndpoint
attribute [local instance 2000] siteOrder

variable {S : Finset Site} {β : ℝ}

/-- The original order is lexicographic. -/
theorem allEarlier_shift (z : S) (P : Set S) (u : Site) (x : S) :
    let i := (spinShiftInclusion S u).vertices
    i x ∈ allEarlier (i z) (i '' P) ↔ x ∈ allEarlier z P := by
  let i := (spinShiftInclusion S u).vertices
  change i x ∈ allEarlier (i z) (i '' P) ↔ _
  simp only [allEarlier,prior,mem_coe,mem_filter,Set.mem_toFinset,i.injective.mem_set_image]
  change (x ∈ P ∧ ∃ k, (∀ j, j < k → (x.val+u) j = (z.val+u) j) ∧
      (x.val+u) k < (z.val+u) k) ↔
    x ∈ P ∧ ∃ k, (∀ j, j < k → x.val j = z.val j) ∧ x.val k < z.val k
  simp only [Pi.add_apply,add_left_inj,add_lt_add_iff_right]

theorem radiusAt_shift (z : S) (u : Site) (x : S) :
    let i := (spinShiftInclusion S u).vertices
    radiusAt _ (i z).val (i x) = radiusAt S z.val x := by
  change maxRadius (x.val+u-(z.val+u)) = _
  rw [add_sub_add_right_eq_sub]
  rfl

theorem beforeMark_shift (z : S) (r : ℕ) (P : Set S) (u : Site) (x : S) :
    let i := (spinShiftInclusion S u).vertices
    i x ∈ beforeMark _ (i z) r (i '' P) ↔ x ∈ beforeMark S z r P :=
  and_congr (allEarlier_shift z P u x) (by rw [radiusAt_shift z u x])

theorem atPin_shift (β : ℝ) (z a : S) (u : Site) (x : S) :
    let i := (spinShiftInclusion S u).vertices
    atPin β (i z) (i a) (i x) = atPin β z a x := by
  let i := (spinShiftInclusion S u).vertices
  have h : (i a).val-(i z).val = a.val-z.val := add_sub_add_right_eq_sub _ _ _
  change atPin β (i z) (i a) (i x) = _
  simp only [atPin,pin,h,i.injective.eq_iff]

theorem pinLocal_shift (β : ℝ) (z b : S) (d r : ℕ) (P : Set S) (u : Site) :
    let i := (spinShiftInclusion S u).vertices
    pinLocal β (i z) (i b) d r (i '' P) = pinLocal β z b d r P :=
  localCost_equiv (spinShiftInclusion S u) (shiftEdges_surjective S u) (spinShift_surjective S u)
    (radiusAt_shift z u) d β z (atPin_shift β z b u) (fun _ => rfl) (beforeMark_shift z r P u)

theorem pinGlobal_shift (hβ : 0 ≤ β) (z b : S) (P : Set S) (u : Site) :
    let i := (spinShiftInclusion S u).vertices
    pinGlobal β (i z) (i b) (i '' P) = pinGlobal β z b P :=
  globalCost_equiv (spinShiftInclusion S u) (shiftEdges_surjective S u) (spinShift_surjective S u)
    hβ z (allEarlier_self z P) (atPin_shift β z b u) (fun _ => rfl) (allEarlier_shift z P u)

theorem pinDeficit_shift (hβ : 0 ≤ β) (z a b : S) (d r : ℕ) (u : Site) :
    let i := (spinShiftInclusion S u).vertices
    pinDeficit β (i z) (i a) (i b) d r = pinDeficit β z a b d r := by
  let i := (spinShiftInclusion S u).vertices
  have hp : poleWeight β (i a).val (i b).val (i z).val = poleWeight β a.val b.val z.val := by
    change G β (z.val+u-(a.val+u)) * G β (z.val+u-(b.val+u)) = _
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
    rfl
  change pinDeficit β (i z) (i a) (i b) d r = _
  rw [pinDeficit,pinDeficit,hp]
  refine congrArg (_ * ·) (remote_equiv (spinShiftInclusion S u) (shiftEdges_surjective S u)
    (spinShift_surjective S u) β z (atPin_shift β z a u) (fun _ => rfl) _ _ ?_)
  intro P
  exact congrArg₂ (· - ·) (pinLocal_shift β z b d r P u) (pinGlobal_shift hβ z b P u)

end
end IsingLattice.Charges
