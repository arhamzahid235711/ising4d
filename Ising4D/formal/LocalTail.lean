import Ising4D.formal.LocalDisconnection

/-!
# Uniform finite-volume error of the local disconnection observable

Whenever the global connection is missed by a window D, the component
of the first root visits a site z outside D. A path switch on the first
root and z changes the first source pair to x,z. Dropping the remaining
constraint costs at most one in the other current. The resulting row
tail is independent of the ambient volume. It is used *before* passing
from fixed terminals to their weighted sum.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Filter
open scoped Topology Classical

variable {β : ℝ}

theorem missed_window (S D : Finset Site) (N : Counts (bonds S)) (a b : Site)
    (hl : ¬ Joins (graph S) N (fun e => e.val ∉ bonds D) a b)
    (hg : Joined (graph S) N a b) :
    ∃ z ∈ S \ D, Joined (graph S) N a z := by
  by_contra! h
  have hin (z : Site) (hz : z ∈ S) (hp : Joined (graph S) N a z) : z ∈ D :=
    by_contra fun hn => h z (mem_sdiff.mpr ⟨hz,hn⟩) hp
  let I := fun e : bonds S => e.val ∉ bonds D
  let P := Joins (graph S) N I a
  have hP (v) (hp : P v) : Joined (graph S) N a v :=
    fun U hu => hp U fun e he _ => hu e he (by simp)
  have hc : ClosedFor (graph S) N (fun _ => False) P := by
    intro e he hi
    have heq := component_closed (graph S) N a e he hi
    by_cases hv : Joined (graph S) N a ((graph S).left e)
    · obtain ⟨⟨hl',hr'⟩,hf⟩ := mem_bonds.mp e.property
      have hd : e.val ∈ bonds D :=
        mem_bonds.mpr ⟨⟨hin _ hl' hv,hin _ hr' (heq.mp hv)⟩,hf⟩
      exact localCluster_closed (graph S) N I a e he (not_not.mpr hd)
    · exact iff_of_false (fun hp => hv (hP _ hp)) (fun hp => hv (heq.mpr (hP _ hp)))
  exact hl ((hg P hc).mp (Joins.refl _ _ _ _))

theorem pair_join_le (hβ : 0 ≤ β) (S : Finset Site) (a x z : Site) (B : Bits Site) :
    eventMass (graph S) (fun _ => β) (pair a x) B (fun N => Joined (graph S) N a z) ≤
      G β (z-x) := by
  have ht := path_switch (graph S) (fun _ => β) (fun _ => β)
    (fun _ => False) (pair a x) B a z (fun _ _ => 1)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
  rw [IsingCurrent.pair_comm a x,pair_chain] at ht
  rw [eventMass, IsingCurrent.pair_comm a x, ht]
  refine (eventMass_mono (graph S) (fun _ => β) (pair x z) (B + pair a z)
    (Q := fun _ => True) (fun _ => hβ) (fun _ _ _ _ _ => trivial)).trans ?_
  rw [eventMass_true]
  exact (mul_le_of_le_one_right (finiteCorr_nonneg S hβ _) (finiteCorr_le_one S hβ _)).trans
    (finiteCorr_pair_le S hβ le_rfl _ _)

/-- A deterministic row tail. It only has its intended meaning under
summability of the free lattice two-point function. -/
def rowTail (β : ℝ) (x : Site) (D : Finset Site) : ℝ :=
  chi β - ∑ z ∈ D, G β (z-x)

theorem sum_sdiff_le_rowTail (hβ : 0 ≤ β) (hs : Summable (G β)) (x : Site)
    (S D : Finset Site) :
    ∑ z ∈ S \ D, G β (z-x) ≤ rowTail β x D := by
  rw [rowTail, le_sub_iff_add_le, ← sum_union sdiff_disjoint, ← G_row_tsum β x]
  exact (G_row_summable hs x).sum_le_tsum _ fun _ _ => G_nonneg hβ _

theorem rowTail_tendsto {β : ℝ} (hs : Summable (G β)) (x : Site) :
    Tendsto (rowTail β x) atTop (𝓝 0) := by
  have ht : Tendsto (fun D : Finset Site => ∑ z ∈ D, G β (z-x)) atTop (𝓝 (chi β)) :=
    by rw [← G_row_tsum β x]; exact (G_row_summable hs x).hasSum
  simpa only [rowTail, sub_self] using ht.const_sub (chi β)

theorem finiteLocalJ_error (hβ : 0 ≤ β) (hs : Summable (G β)) (D : Finset Site)
    (a x b y : Site) (S : Finset Site) :
    finiteLocalJ β D a x b y S ≤
      disconnection (graph S) (fun _ => β) a x b y + rowTail β x D := by
  let P := fun N => ¬Joins (graph S) N (fun e => e.val ∉ bonds D) a b
  let Q := fun N => Joined (graph S) N a b
  rw [finiteLocalJ,eventMass_split (graph S) _ _ _ P Q,add_comm]
  apply add_le_add
  · exact eventMass_mono _ _ _ _ (fun _ => hβ) (fun _ _ _ _ h => h.2)
  · refine (eventMass_cover _ _ _ _ (fun _ => hβ) _
      (fun z N => Joined (graph S) N a z) (S \ D)
      (fun n m _ _ hp => missed_window S D (n+m) a b hp.1 hp.2)).trans ?_
    exact (sum_le_sum fun z _ => pair_join_le hβ S a x z (pair b y)).trans
      (sum_sdiff_le_rowTail hβ hs x S D)

theorem localJ_error (hβ : 0 ≤ β) (hs : Summable (G β)) (D : Finset Site)
    (a x b y : Site) : localJ β D a x b y ≤ J β a x b y + rowTail β x D :=
  le_of_tendsto_of_tendsto (finiteLocalJ_tendsto hβ D a x b y)
    ((disconnection_tendsto hβ a x b y).add_const _)
    (Eventually.of_forall (finiteLocalJ_error hβ hs D a x b y))

theorem localJ_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (a x b y : Site) :
    Tendsto (fun D => localJ β D a x b y) atTop (𝓝 (J β a x b y)) := by
  have h := (rowTail_tendsto hs x).const_add (J β a x b y)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun D => J_le_localJ hβ D a x b y) (fun D => localJ_error hβ hs D a x b y)

end
end IsingLattice
