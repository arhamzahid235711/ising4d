import Ising4D.formal.CurrentMeasure
import Ising4D.formal.LocalTail

/-!
# The global disconnection event in the actual product current measure

There are countably many labelled edges. The same graph-theoretic
definition of connectivity is used on the infinite graph and finite
windows. A connection uses a finite path, hence some box. This makes
the global disconnection event a decreasing intersection of cylinders.
At a summable temperature its measure equals the spin expression J.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

def latticeGraph : Bonds Edge Site where
  left e := e.val.1
  right e := e.val.2
  ne e := forward_ne e.property

def joinedWindow (D : Finset Site) (N : Counts Edge) (a b : Site) : Prop :=
  Joined (windowGraph (window D)) ((window D).restrict N) a b

theorem joinedWindow_mono {D F : Finset Site} {N : Counts Edge} {a b : Site}
    (h : D ⊆ F) (hp : joinedWindow D N a b) : joinedWindow F N a b := by
  intro U hu
  exact hp U fun e he hi => hu ⟨e.val,window_mono h e.property⟩ he hi

theorem joinedWindow_full {D : Finset Site} {N : Counts Edge} {a b : Site}
    (hp : joinedWindow D N a b) : Joined latticeGraph N a b :=
  fun U hu => hp U fun e he hi => hu e.val he hi

theorem joinedWindow_edge (N : Counts Edge) (e : Edge) (he : 0 < N e) :
    ∃ r, joinedWindow (box r) N (latticeGraph.left e) (latticeGraph.right e) := by
  let r := max (l1 e.val.1) (l1 e.val.2)
  have hl : e.val.1 ∈ box r := box_mono (le_max_left _ _) (self_mem_box _)
  have hr : e.val.2 ∈ box r := box_mono (le_max_right _ _) (self_mem_box _)
  have hw : e ∈ window (box r) := mem_window.mpr (mem_bonds.mpr ⟨⟨hl,hr⟩,e.property⟩)
  exact ⟨r,Joins.edge (windowGraph (window (box r))) _ _ ⟨e,hw⟩ he (by simp)⟩

theorem joined_iff_window (N : Counts Edge) (a b : Site) :
    Joined latticeGraph N a b ↔ ∃ r, joinedWindow (box r) N a b := by
  constructor
  · intro hp
    let P := fun z => ∃ r, joinedWindow (box r) N a z
    have hc : ClosedFor latticeGraph N (fun _ => False) P := by
      intro e he _
      obtain ⟨s,hs⟩ := joinedWindow_edge N e he
      constructor
      · rintro ⟨r,hr⟩
        exact ⟨max r s, Joins.trans (joinedWindow_mono (box_mono (le_max_left r s)) hr)
          (joinedWindow_mono (box_mono (le_max_right r s)) hs)⟩
      · rintro ⟨r,hr⟩
        exact ⟨max r s, Joins.trans (joinedWindow_mono (box_mono (le_max_left r s)) hr)
          (Joins.symm (joinedWindow_mono (box_mono (le_max_right r s)) hs))⟩
    exact (hp P hc).mp ⟨0,Joins.refl _ _ _ _⟩
  · rintro ⟨r,hr⟩
    exact joinedWindow_full hr

def avoidWindow (D : Finset Site) (a b : Site) : Set (Counts Edge × Counts Edge) :=
  {p | ¬ joinedWindow D (p.1+p.2) a b}

def avoid (a b : Site) : Set (Counts Edge × Counts Edge) :=
  {p | ¬ Joined latticeGraph (p.1+p.2) a b}

theorem avoidWindow_eq (D : Finset Site) (a b : Site) :
    avoidWindow D a b =
      pairCylinder (window D) {p | ¬Joined (windowGraph (window D)) (p.1+p.2) a b} := rfl

theorem avoidWindow_measurable (D : Finset Site) (a b : Site) :
    MeasurableSet (avoidWindow D a b) := by
  rw [avoidWindow_eq]
  exact pairCylinder_measurable _ _

theorem avoidWindow_antitone (a b : Site) : Antitone (fun r => avoidWindow (box r) a b) :=
  fun _ _ h _ hn hp => hn (joinedWindow_mono (box_mono h) hp)

theorem avoid_eq_iInter (a b : Site) : avoid a b = ⋂ r, avoidWindow (box r) a b := by
  ext p
  simp only [avoid,avoidWindow,Set.mem_setOf,Set.mem_iInter,joined_iff_window,not_exists]

theorem avoid_measurable (a b : Site) : MeasurableSet (avoid a b) := by
  rw [avoid_eq_iInter]
  exact MeasurableSet.iInter fun _ => avoidWindow_measurable _ _ _

variable {β : ℝ}

theorem measure_avoidWindow (hβ : 0 ≤ β) (D : Finset Site) (a x b y : Site) :
    ((measure β (pair a x)).prod (measure β (pair b y))) (avoidWindow D a b) =
      ENNReal.ofReal (localJ β D a x b y) := by
  rw [avoidWindow_eq,measure_pairCylinder hβ,localJ]
  congr 2

theorem measure_avoid (hβ : 0 ≤ β) (hs : Summable (G β)) (a x b y : Site) :
    ((measure β (pair a x)).prod (measure β (pair b y))) (avoid a b) =
      ENNReal.ofReal (J β a x b y) := by
  let μ := (measure β (pair a x)).prod (measure β (pair b y))
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun r => (avoidWindow_measurable (box r) a b).nullMeasurableSet)
    (avoidWindow_antitone a b) ⟨0,measure_ne_top _ _⟩
  rw [← avoid_eq_iInter] at ht
  refine tendsto_nhds_unique ht ?_
  exact (ENNReal.tendsto_ofReal ((localJ_tendsto hβ hs a x b y).comp tendsto_box)).congr
    (fun r => (measure_avoidWindow hβ (box r) a x b y).symm)

end
end IsingLattice.Cylinder
