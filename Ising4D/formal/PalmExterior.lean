import Ising4D.formal.PalmErrors
import Ising4D.formal.InfraredSum

/-!
# Detector support inside the geometric observations

The outer detector tests bonds which are not wholly in box m.
On the nearest-neighbour lattice every such bond has both endpoints
outside the strictly smaller box N, even if one endpoint is in box m.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

variable {β δ : ℝ} {D : Finset Site} {l m N : ℕ}

def bothOut (D : Finset Site) (N : ℕ) (e : window D) : Prop :=
  e.val.val.1 ∉ box N ∧ e.val.val.2 ∉ box N

def exteriorData (D : Finset Site) (N : ℕ) (p : Arm (window D)) : ObservedCounts D :=
  visible (bothOut D N) p.2

theorem forward_boxes {x y : Site} (h : Forward x y) :
    maxRadius x ≤ maxRadius y + 1 ∧ maxRadius y ≤ maxRadius x + 1 := by
  obtain ⟨i,rfl⟩ := h
  have hl := maxRadius_le_l1 (step i)
  have hr := maxRadius_le_l1 (-step i)
  rw [l1_step] at hl
  rw [l1_neg,l1_step] at hr
  have hx := maxRadius_add_le (x+step i) (-step i)
  rw [add_neg_cancel_right] at hx
  exact ⟨hx.trans (Nat.add_le_add_left hr _),
    (maxRadius_add_le _ _).trans (Nat.add_le_add_left hl _)⟩

theorem outside_both (hn : N < m) (e : window D) (he : outside D (box m) e) :
    bothOut D N e := by
  obtain ⟨hx,hy⟩ := forward_boxes e.val.property
  have ho : ¬ (maxRadius e.val.val.1 ≤ m ∧ maxRadius e.val.val.2 ≤ m) :=
    fun h => he (mem_window.mpr (mem_bonds.mpr
      ⟨⟨maxRadius_le.mp h.1,maxRadius_le.mp h.2⟩,e.val.property⟩))
  unfold bothOut
  rw [← maxRadius_le,← maxRadius_le]
  omega

theorem outer_after_exterior (hn : N < m) (p : Arm (window D)) :
    visible (outside D (box m)) (exteriorData D N p) = outerData D (box m) p := by
  funext e
  by_cases h : outside D (box m) e
  · simp [visible,exteriorData,outerData,h,outside_both hn e h]
  · simp [visible,outerData,h]

/-- The joint comparison for the one current in the paper. Split
compares its restrictions with two independent copies of the same
weighted current. -/
def ExteriorTV (hβ : 0 ≤ β) (hG : Summable (G β)) (D : Finset Site) (l N : ℕ)
    (δ : ℝ) : Prop :=
  (armWeights hβ hG 0 (window D)).Split (innerData D (box l)) (exteriorData D N) δ

theorem ExteriorTV.detectors (hβ : 0 ≤ β) (hG : Summable (G β))
    (h : ExteriorTV hβ hG D l N δ) (hn : N < m) :
    ArmTV hβ hG D (box l) (box m) δ := by
  have hm := PalmWeights.Split.map h id (visible (outside D (box m)))
  simpa only [id_eq,outer_after_exterior hn] using hm

end
end IsingLattice.Cylinder
