import Ising4D.formal.PalmRadii

/-!
# Exact translation of the missed-connection event

The proof transports a finite event before taking free-volume limits
on the explored component. The resulting equality holds at every
summable temperature and every pair of finite observation windows.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {β θ H K δ η ε σ : ℝ} {L R U M : ℕ} {o : Site}


def rootMiss (o : Site) (A B : Finset Site) : Set CurrentPair :=
  {p | ∃ z ∈ A, Joined latticeGraph (p.1+p.2) o z ∧ ¬joinedWindow B (p.1+p.2) o z}

theorem rootMiss_measurable (o : Site) (A B : Finset Site) :
    MeasurableSet (rootMiss o A B) := by
  have he : rootMiss o A B = ⋃ z ∈ A, (avoid o z)ᶜ ∩ avoidWindow B o z := by
    ext p
    simp [rootMiss,avoid,avoidWindow,and_left_comm]
  rw [he]
  exact MeasurableSet.biUnion A.countable_toSet fun z _ =>
    (avoid_measurable _ _).compl.inter (avoidWindow_measurable _ _ _)

theorem reads_rootMiss (o : Site) (A B : Finset Site) :
    ReadsComponents {o} (rootMiss o A B) := by
  intro p q h
  simp only [rootMiss,Set.mem_setOf_eq,window_join_iff,IsingCurrent.Joined,
    h.sum (mem_singleton_self _)]

theorem shift_joins (S : Finset Site) (o a b : Site) (n : Counts (bonds S))
    (I : bonds S → Prop) (J : bonds (S.map (shift o)) → Prop)
    (h : ∀ e, J (shiftEdges S o e) ↔ I e) :
    Joins (graph (S.map (shift o))) (pad (shiftEdges S o) n) J (a+o) (b+o) ↔
      Joins (graph S) n I a b := by
  let i := shiftInclusion S o
  change i.vertices b ∈ localCluster (graph (S.map (shift o))) (pad i.edges n) J
    (i.vertices a) ↔ b ∈ localCluster (graph S) n I a
  rw [Trail.localCluster_pad i I J h]
  exact i.vertices.injective.mem_set_image

theorem label_window_iff (S B : Finset Site) (e : bonds S) :
    label S e ∈ window B ↔ e.val.1 ∈ B ∧ e.val.2 ∈ B :=
  ⟨fun h => (mem_bonds.mp (mem_window.mp h)).1,fun h =>
    mem_window.mpr (mem_bonds.mpr ⟨h,(label S e).property⟩)⟩

theorem shift_label_window (S B : Finset Site) (o : Site) (e : bonds S) :
    label (S.map (shift o)) (shiftEdges S o e) ∈ window (B.map (shift o)) ↔
      label S e ∈ window B := by
  rw [label_window_iff,label_window_iff]
  change shift o e.val.1 ∈ B.map (shift o) ∧ shift o e.val.2 ∈ B.map (shift o) ↔ _
  rw [Finset.mem_map',Finset.mem_map']

theorem padPair_rootMiss (S A B : Finset Site) (o : Site) (n m : Counts (bonds S)) :
    padPair (S.map (shift o)) (pad (shiftEdges S o) n) (pad (shiftEdges S o) m) ∈
        rootMiss o (A.map (shift o)) (B.map (shift o)) ↔
      padPair S n m ∈ globalMiss A B := by
  have hu (x : Site) : Joined (graph (S.map (shift o))) (pad (shiftEdges S o) (n+m)) o (x+o) ↔
      Joined (graph S) (n+m) 0 x := by
    simpa only [zero_add] using shift_joins S o 0 x (n+m)
      (fun _ => False) (fun _ => False) (fun _ => Iff.rfl)
  have hw (x : Site) : Joins (graph (S.map (shift o))) (pad (shiftEdges S o) (n+m))
      (fun e => label _ e ∉ window (B.map (shift o))) o (x+o) ↔
      Joins (graph S) (n+m) (fun e => label _ e ∉ window B) 0 x := by
    simpa only [zero_add] using shift_joins S o 0 x (n+m)
      (fun e => label _ e ∉ window B) (fun e => label _ e ∉ window (B.map (shift o)))
      (fun e => not_congr (shift_label_window S B o e))
  unfold IsingCurrent.Joined at hu
  simp only [rootMiss,globalMiss,Set.mem_setOf_eq,padPair,window_join_iff,← pad_add,
    IsingCurrent.Joined,joins_padded]
  constructor
  · rintro ⟨z,hz,hj,he⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact ⟨x,hx,(hu x).mp hj,mt (hw x).mpr he⟩
  · rintro ⟨x,hx,hj,he⟩
    exact ⟨x+o,mem_map.mpr ⟨x,hx,rfl⟩,(hu x).mpr hj,mt (hw x).mp he⟩

theorem padded_rootMiss (hβ : 0 ≤ β) (S A B : Finset Site) (o x y : Site) :
    (padded β (pair o (x+o)) (pair o (y+o)) (shiftCluster o S)).real
        (rootMiss o (A.map (shift o)) (B.map (shift o))) =
    (padded β (pair 0 x) (pair 0 y) S).real (globalMiss A B) := by
  rw [padded_real hβ,padded_real hβ,shiftCluster_apply]
  let i := shiftInclusion S o
  have he : pad i.edges (fun _ => β) = fun _ => β := by
    funext f
    obtain ⟨e,rfl⟩ := shiftEdges_surjective S o f
    exact pad_image i.edges (fun _ => β) e
  have hp := i.pairW_pad (fun _ => β) (fun _ => β) (pair 0 x) (pair 0 y)
  rw [he,pad_pair,pad_pair,show i.vertices 0 = o from zero_add o,
    show i.vertices x = x+o from rfl,show i.vertices y = y+o from rfl] at hp
  rw [hp]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  exact if_congr (padPair_rootMiss S A B o n m) rfl rfl

theorem rootMiss_shift (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (A B : Finset Site) :
    (starCurrent β o).prod (starCurrent β o) (rootMiss o (A.map (shift o)) (B.map (shift o))) =
      (starCurrent β 0).prod (starCurrent β 0) (globalMiss A B) := by
  rw [star_pair_apply hβ hs _ _ _ (rootMiss_measurable _ _ _),
    star_pair_apply hβ hs _ _ _ (globalMiss_measurable A B)]
  let i := (Equiv.addRight o).prodCongr (Equiv.addRight o)
  rw [← i.tsum_eq]
  refine congrArg (· / _) (tsum_congr fun p => ?_)
  have hu := (component_tendsto hβ hs (supported_pair o (p.1+o)) (pair o (p.2+o))
    (reads_rootMiss o (A.map (shift o)) (B.map (shift o)))).comp (shiftCluster_tendsto o)
  simp only [Function.comp_def,padded_rootMiss hβ] at hu
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (tendsto_nhds_unique hu (component_tendsto hβ hs (supported_pair 0 p.1)
      (pair 0 p.2) (reads_globalMiss A B)))


end
end IsingLattice.Cylinder
