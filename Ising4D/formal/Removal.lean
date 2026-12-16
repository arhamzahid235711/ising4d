import Ising4D.formal.UniversalDiscard
import Ising4D.formal.PinVisitPoint

/-!
# All ordinary and pinned orientations in one nonnegative remainder

Sum the pointwise cost over the two choices of pin and every
possible root at distance at most one from the origin. Repeated
roots and missing neighbours in a finite volume are allowed.
-/

namespace IsingLattice.Charges.Removal

noncomputable section

open Finset Narrow PalmEstimate Thermal
open scoped Classical

variable {S : Finset Site} {t s : ℝ}

def exterior (r : ℕ) (P : Set S) : Set S :=
  P ∩ {v | r < maxRadius v.val}

def localRoots (S : Finset Site) := univ.filter (fun a : S => l1 a.val ≤ 1)

def raw (t s : ℝ) (x y : Site) (P : Set S) : ℝ :=
  ∑ pinned : Bool, ∑ a ∈ localRoots S, ∑ v ∈ (exterior (radius 385 t) P).toFinset,
    if universalKeep t s x y a.val pinned v.val then 0
    else Shifted.endLeg (betaC-s) pinned y a.val v.val

theorem localRoots_card (S : Finset Site) : (localRoots S).card ≤ 81 := by
  have hl : (localRoots S).map (Function.Embedding.subtype (· ∈ S)) ⊆ box 1 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    exact maxRadius_le.mp ((maxRadius_le_l1 a.val).trans (mem_filter.mp ha).2)
  have hc := card_le_card hl
  rw [card_map,box_card] at hc
  exact hc

theorem entry_nonneg (hγ : 0 ≤ betaC-s) (t : ℝ) (x y a : Site) (pinned : Bool) (v : Site) :
    0 ≤ (if universalKeep t s x y a pinned v then 0
      else Shifted.endLeg (betaC-s) pinned y a v) := by
  split
  · exact le_rfl
  unfold Shifted.endLeg
  refine mul_nonneg (G_nonneg hγ _) ?_
  split
  · exact div_nonneg (G_nonneg hγ _) (G_nonneg hγ _)
  exact zero_le_one

theorem raw_nonneg (hγ : 0 ≤ betaC-s) (t : ℝ) (x y : Site) (P : Set S) :
    0 ≤ raw t s x y P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    entry_nonneg hγ _ _ _ _ _ _

theorem raw_ge (hγ : 0 ≤ betaC-s) (x y : Site) (a : S) (ha : l1 a.val ≤ 1)
    (pinned : Bool) (P : Set S) :
    (∑ v ∈ (exterior (radius 385 t) P).toFinset,
      if universalKeep t s x y a.val pinned v.val then 0
      else Shifted.endLeg (betaC-s) pinned y a.val v.val) ≤ raw t s x y P := by
  let F (b : Bool) (u : S) := ∑ v ∈ (exterior (radius 385 t) P).toFinset,
    if universalKeep t s x y u.val b v.val then 0
    else Shifted.endLeg (betaC-s) b y u.val v.val
  have hp (b : Bool) (u : S) : 0 ≤ F b u :=
    sum_nonneg fun _ _ => entry_nonneg hγ _ _ _ _ _ _
  have ha' : a ∈ localRoots S := mem_filter.mpr ⟨mem_univ a,ha⟩
  have hf (b : Bool) : 0 ≤ ∑ u ∈ localRoots S, F b u := sum_nonneg fun u _ => hp b u
  exact (single_le_sum (f := F pinned) (fun u _ => hp pinned u) ha').trans
    (single_le_sum (f := fun b => ∑ u ∈ localRoots S, F b u)
      (fun b _ => hf b) (mem_univ pinned))

end
end IsingLattice.Charges.Removal
