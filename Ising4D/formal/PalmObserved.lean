import Ising4D.formal.PalmDraw

/-!
# From finite joint mixing to the arm law on the lattice

A bond visible to the inner detector has both endpoints in the inner
box. Both endpoints used by the exterior comparison are outside the
outer box. The finite comparison can therefore be used even when its
cuts are expressed using only the left endpoint.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

variable {β δ : ℝ} {l N : ℕ} {D S : Finset Site}

theorem readCounts_observes (h : window D ⊆ window S) (l N : ℕ)
    (F : ObservedCounts D → ObservedCounts D → ℝ) :
    PairObserves (insideCut S 0 l) (outsideCut S 0 N)
      (fun n m => F (visible (inside D (box l)) (readCounts (window D) S n))
        (visible (bothOut D N) (readCounts (window D) S m))) := by
  intro n m n' m' hi ho
  simp only [readCounts_eq h]
  apply congrArg₂ F
  · funext e
    unfold visible
    by_cases he : inside D (box l) e
    · rw [if_pos he,if_pos he]
      apply hi
      change maxRadius (e.val.val.1-0) ≤ l
      rw [sub_zero]
      exact maxRadius_le.mpr (mem_bonds.mp (mem_window.mp he)).1.1
    · rw [if_neg he,if_neg he]
  · funext e
    unfold visible
    by_cases he : bothOut D N e
    · rw [if_pos he,if_pos he]
      apply ho
      change N < maxRadius (e.val.val.1-0)
      rw [sub_zero]
      exact lt_of_not_ge (fun hn => he.1 (maxRadius_le.mp hn))
    · rw [if_neg he,if_neg he]

set_option maxHeartbeats 600000 in
theorem FullComparison.exterior (h : FullComparison β l N δ) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (D : Finset Site) :
    ExteriorTV hβ hs D l N δ := by
  intro F hf
  let H := window D
  let f : Counts H → Counts H → ℝ := fun n m =>
    F (visible (inside D (box l)) n) (visible (bothOut D N) m)
  have hb (n m) : |f n m| ≤ 1 := hf _ _
  let W := armWeights hβ hs 0 H
  have hd := windowDraw_tendsto hβ hs H (fun _ q => f q q) (fun q => f q q)
    (fun _ q => hb q q) (fun _ => tendsto_const_nhds)
  have hp := windowDraw_tendsto hβ hs H
    (fun S n => windowDraw β H (f n) S) (fun n => W.avg (fun q => f n q.2))
    (fun S n => windowDraw_bound hβ hs H (f n) (hb n) S)
    (fun n => windowDraw_tendsto hβ hs H (fun _ => f n) (f n)
      (fun _ => hb n) (fun _ => tendsto_const_nhds))
  apply le_of_tendsto (hd.sub hp).abs
  filter_upwards [h,eventually_site 0,eventually_window (window D)] with S hS h0 hw
  let a : S := ⟨0,h0⟩
  simp only [windowDraw_eq β H S a rfl]
  exact hS a rfl _ (readCounts_observes hw l N F) (fun _ _ => hf _ _)

theorem FullComparison.armTV (h : FullComparison β l N δ) (hβ : 0 ≤ β)
    (hs : Summable (G β)) {m : ℕ} (hn : N < m) (D : Finset Site) :
    ArmTV hβ hs D (box l) (box m) δ :=
  ExteriorTV.detectors hβ hs (h.exterior hβ hs D) hn

/-- Exact budget after removal of the auxiliary observation window.
The detector probabilities in this statement are for the infinite
starred currents. -/
theorem FullComparison.countTV (h : FullComparison β l N δ) (hβ : 0 ≤ β)
    (hs : Summable (G β)) {L m r U : ℕ} (hn : N < m) {ε η : ℝ}
    (he : 0 ≤ ε) (hf : 0 ≤ η)
    (hi : ((starCurrent β 0).prod (starCurrent β 0))
      (globalMiss (box L) (box l)) ≤ ENNReal.ofReal ε)
    (ho : ((starCurrent β 0).prod (starCurrent β 0))
      (globalExtra (box m) (radialBand r U)) ≤ ENNReal.ofReal η) :
    PalmEstimate.CountTV β L r U (4*δ + 8*(ε+η)) :=
  countTV_global hβ hs L l m r U he hf (Eventually.of_forall (h.armTV hβ hs hn)) hi ho


end
end IsingLattice.Cylinder
