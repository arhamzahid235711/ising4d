import Ising4D.formal.PalmMissShift
import Ising4D.formal.PalmDiscreteMoment

/-!
# Local observations of four infinite currents

A site is counted only when both pairs connect it to the root
using bonds lying wholly in the observation box. The smaller
counting box is independent of the paths' observation box.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {β θ H K δ η ε σ : ℝ} {L R U M : ℕ} {o : Site}

open PalmEstimate

abbrev FourCurrents := CurrentPair × CurrentPair

def nearBox (o : Site) (r : ℕ) := (box r).map (shift o)

def reaches (o : Site) (U : ℕ) (z : Site) (p : CurrentPair) :=
  joinedWindow (nearBox o U) (p.1+p.2) o z

def localCount (o : Site) (U R : ℕ) (p : FourCurrents) : ℕ :=
  ((nearBox o R).filter fun z => reaches o U z p.1 ∧ reaches o U z p.2).card

def localLow (o : Site) (U R : ℕ) (u : ℝ) : Set FourCurrents :=
  {p | (localCount o U R p:ℝ) ≤ u}

theorem nearBox_mono (o : Site) (h : L ≤ R) : nearBox o L ⊆ nearBox o R :=
  map_subset_map.mpr (box_mono h)

theorem localCount_one (o : Site) (U R : ℕ) (p : FourCurrents) : 1 ≤ localCount o U R p := by
  apply card_pos.mpr
  have hz : o ∈ nearBox o R :=
    mem_map.mpr ⟨0,by simp [mem_box],zero_add o⟩
  exact ⟨o,mem_filter.mpr ⟨hz,Joins.refl _ _ _ _,Joins.refl _ _ _ _⟩⟩

theorem reaches_measurable (o : Site) (U : ℕ) (z : Site) :
    MeasurableSet {p | reaches o U z p} := by
  have hm := (avoidWindow_measurable (nearBox o U) o z).compl
  simpa only [avoidWindow,Set.compl_setOf,not_not] using hm

theorem localCount_measurable (o : Site) (U R : ℕ) : Measurable (localCount o U R) := by
  have he : localCount o U R = fun p =>
      ∑ z ∈ nearBox o R, if reaches o U z p.1 ∧ reaches o U z p.2 then 1 else 0 := by
    funext p
    rw [localCount,sum_boole,Nat.cast_id]
  rw [he]
  refine Finset.measurable_sum _ fun z _ => Measurable.ite ?_ measurable_const measurable_const
  exact (reaches_measurable o U z).prod (reaches_measurable o U z)

theorem localLow_measurable (o : Site) (U R : ℕ) (u : ℝ) :
    MeasurableSet (localLow o U R u) :=
  measurableSet_le ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    (localCount_measurable o U R)) measurable_const

def localRead (o : Site) (U : ℕ) (n : Counts Edge) : Counts (window (nearBox o U)) :=
  (window (nearBox o U)).restrict n

theorem reaches_read (o : Site) (U : ℕ) (z : Site) (p q : CurrentPair)
    (h₁ : localRead o U p.1 = localRead o U q.1)
    (h₂ : localRead o U p.2 = localRead o U q.2) : reaches o U z p ↔ reaches o U z q := by
  have he : (window (nearBox o U)).restrict (π := fun _ => ℕ) (p.1+p.2) =
      (window (nearBox o U)).restrict (π := fun _ => ℕ) (q.1+q.2) :=
    congrArg₂ (·+·) h₁ h₂
  unfold reaches joinedWindow
  rw [he]

theorem count_read (o : Site) (U R : ℕ) (p q : FourCurrents)
    (h₁ : localRead o U p.1.1 = localRead o U q.1.1)
    (h₂ : localRead o U p.1.2 = localRead o U q.1.2)
    (h₃ : localRead o U p.2.1 = localRead o U q.2.1)
    (h₄ : localRead o U p.2.2 = localRead o U q.2.2) :
    localCount o U R p = localCount o U R q := by
  unfold localCount
  exact congrArg card (filter_congr fun z _ =>
    and_congr (reaches_read o U z p.1 q.1 h₁ h₂) (reaches_read o U z p.2 q.2 h₃ h₄))

theorem count_inside (o : Site) (h : L ≤ R) (U : ℕ) (p : FourCurrents)
    (P : PalmPair) (hp : p ∈ componentEvent o P.1 ×ˢ componentEvent o P.2)
    (h₁ : p.1 ∉ rootMiss o (nearBox o L) (nearBox o U))
    (h₂ : p.2 ∉ rootMiss o (nearBox o L) (nearBox o U)) :
    commonCount (nearBox o L) P ≤ (localCount o U R p:ℝ) := by
  have hc (q : CurrentPair) (K : Finset Site) (hq : q ∈ componentEvent o K)
      (hn : q ∉ rootMiss o (nearBox o L) (nearBox o U))
      (z : Site) (hz : z ∈ nearBox o L) (hk : z ∈ K) : reaches o U z q := by
    have he : cluster latticeGraph (q.1+q.2) o = (K : Set Site) := hq
    have hj : Joined latticeGraph (q.1+q.2) o z := by
      rw [← mem_cluster,he]
      exact hk
    exact not_not.mp (fun hm => hn ⟨z,hz,hj,hm⟩)
  rw [commonCount_card,localCount,Nat.cast_le]
  apply card_le_card
  intro z hz
  obtain ⟨hb,hk⟩ := mem_inter.mp hz
  obtain ⟨hK,hP⟩ := mem_inter.mp hk
  exact mem_filter.mpr ⟨nearBox_mono o h hb,hc _ _ hp.1 h₁ z hb hK,hc _ _ hp.2 h₂ z hb hP⟩


end
end IsingLattice.Cylinder
