import Ising4D.formal.PalmEvents
import Ising4D.formal.Detnear

/-!
# Reading lattice detector failures in a finite free volume

A finite-volume pair is padded by zeros everywhere off its bonds.
For the missed inner connection both endpoints of each local bond
must be in the detector box.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

variable {β δ : ℝ} {l N : ℕ} {D S : Finset Site}

open IsingCurrent.Detector IsingCurrent.Trail

theorem padded_event_spin (hβ : 0 ≤ β) (S : Finset Site) (a x y : S)
    (U : Set CurrentPair) :
    (padded β (pair a.val x.val) (pair a.val y.val) S).real U =
    pairW (spinGraph S) (fun _ => β) (fun _ => β) (pair a x) (pair a y)
      (eventTest fun n m => padPair S n m ∈ U) := by
  rw [padded_real hβ]
  let i := spinInclusion S
  have he : pad i.edges (fun _ => β) = fun _ => β :=
    funext fun e => pad_image i.edges (fun _ => β) e
  have hm : ∀ n : Counts (bonds S), pad i.edges n = n :=
    fun n => funext fun e => pad_image i.edges n e
  have hp := i.pairW_pad (fun _ => β) (fun _ => β) (pair a x) (pair a y)
  rw [he,pad_pair,pad_pair] at hp
  change pairW (graph S) _ _ (pair (i.vertices a) (i.vertices x))
    (pair (i.vertices a) (i.vertices y)) _ = _
  rw [hp]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  rw [hm,hm]
  rfl

theorem spin_join_pad (S : Finset Site) (n m : Counts (bonds S)) (a z : S) :
    Joined latticeGraph ((padPair S n m).1+(padPair S n m).2) a.val z.val ↔
    Joined (spinGraph S) (n+m) a z := by
  let i := spinInclusion S
  have hp : pad i.edges (n+m) = n+m :=
    funext fun e => pad_image i.edges (n+m) e
  simp only [padPair,← pad_add,IsingCurrent.Joined,joins_padded]
  change Joined (graph S) (n+m) (i.vertices a) (i.vertices z) ↔ Joined (spinGraph S) (n+m) a z
  nth_rw 1 [← hp]
  rw [← mem_cluster,i.cluster_pad,← mem_cluster]
  simp only [Set.mem_image,i.vertices.injective.eq_iff,exists_eq_right]

theorem spin_window_pad (S : Finset Site) (n m : Counts (bonds S)) (a z : S) (l : ℕ)
    (h : Joins (spinGraph S) (n+m) (above (spinGraph S) (radiusAt S 0) l) a z) :
    joinedWindow (box l) ((padPair S n m).1+(padPair S n m).2) a.val z.val := by
  simp only [window_join_iff,padPair,← pad_add,joins_padded]
  intro P hP
  apply h (fun x => P x.val)
  intro e he hi
  apply hP e he
  apply not_not.mpr
  apply mem_window.mpr
  apply mem_bonds.mpr
  have hleft : maxRadius (e.val.1-0) ≤ l := le_of_not_gt (fun h => hi (Or.inl h))
  have hright : maxRadius (e.val.2-0) ≤ l := le_of_not_gt (fun h => hi (Or.inr h))
  rw [sub_zero] at hleft hright
  exact ⟨⟨maxRadius_le.mp hleft,maxRadius_le.mp hright⟩,(label S e).property⟩

theorem globalMiss_padded {L : ℕ} (hS : box L ⊆ S) (a : S) (ha : a.val = 0)
    (n m : Counts (bonds S)) (hp : padPair S n m ∈ globalMiss (box L) (box l)) :
    Miss (spinGraph S) (n+m) a (radiusAt S 0) L l := by
  obtain ⟨z,hz,hj,hw⟩ := hp
  let b : S := ⟨z,hS hz⟩
  have hb : radiusAt S 0 b ≤ L := by
    change maxRadius (z-0) ≤ L
    rw [sub_zero]
    exact maxRadius_le.mpr hz
  rw [← ha] at hj hw
  exact ⟨b,hb,(spin_join_pad S n m a b).mp hj, fun h => hw (spin_window_pad S n m a b l h)⟩

theorem globalExtra_padded {m : ℕ} {R : Finset Site} (hS : R ⊆ S) (hC : box m ⊆ S)
    (a : S) (ha : a.val = 0) (n k : Counts (bonds S))
    (hp : padPair S n k ∈ globalExtra (box m) R) :
    ∃ q z : S, spinRadius S q ≤ m ∧ z.val ∈ R ∧
      Joined (spinGraph S) (n+k) q z ∧ ¬ Joined (spinGraph S) (n+k) a z := by
  obtain ⟨z,hz,hj,q,hq,hp⟩ := hp
  let b : S := ⟨z,hS hz⟩
  let c : S := ⟨q,hC hq⟩
  rw [← ha] at hj
  exact ⟨c,b,maxRadius_le.mpr hq,hz,(spin_join_pad S n k b c).mp hp |>.symm,
    fun h => hj ((spin_join_pad S n k a b).mpr h)⟩


end
end IsingLattice.Cylinder
