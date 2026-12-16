import Ising4D.formal.GlobalDisconnection
import Ising4D.formal.SimonLieb

/-!
# Almost sure parity of the free lattice current

Every vertex has a finite set of incident bond labels. Their counts
make the prescribed parity a cylinder event, even in the infinite
volume. Countability gives the simultaneous assertion at every site.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter Finset
open scoped Topology Classical

/-- All incident edges are visible inside this vertex-dependent box. -/
def incidentEdges (v : Site) : Finset Edge :=
  (window (box (l1 v+1))).filter fun e => v = latticeGraph.left e ∨ v = latticeGraph.right e

theorem mem_incidentEdges (v : Site) (e : Edge) :
    e ∈ incidentEdges v ↔ v = latticeGraph.left e ∨ v = latticeGraph.right e := by
  rw [incidentEdges,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hd : l1 (e.val.2-e.val.1) = 1 := (nearest _ _).mpr (Or.inl e.property)
  refine mem_window.mpr (mem_bonds.mpr ⟨?_,e.property⟩)
  have hm := box_mono (Nat.le_succ (l1 v)) (self_mem_box v)
  rcases h with rfl|rfl
  · exact ⟨hm,Simon.neighbour_mem (self_mem_box _) hd⟩
  · exact ⟨Simon.neighbour_mem (self_mem_box _) (by rw [← neg_sub,l1_neg]; exact hd),hm⟩

def parity (v : Site) (q : Counts (incidentEdges v)) : Fin 2 := ∑ e, (q e : Fin 2)

def boundary (n : Counts Edge) : Bits Site :=
  fun v => parity v ((incidentEdges v).restrict n)

theorem boundary_eq (n : Counts Edge) (v : Site) :
    boundary n v = ∑ e ∈ incidentEdges v, (n e : Fin 2) := by
  rw [← sum_coe_sort]
  rfl

theorem parity_reindex (v : Site) (H : Finset Edge) (S : Finset Site) (h : H ⊆ window S)
    (hH : ∀ e, e ∈ H ↔ v = latticeGraph.left e ∨ v = latticeGraph.right e)
    (n : Counts (bonds S)) :
    (∑ e, (readCounts H S n e : Fin 2)) = (graph S).boundary n v := by
  rw [readCounts_eq h,Bonds.boundary]
  refine sum_bij (fun e _ => (embedding h).edges e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e _
    exact (Bonds.mem_inc (graph S) v _).mpr ((hH _).mp e.property)
  · exact fun _ _ _ _ he => (embedding h).edges.injective he
  · intro e he
    have hm : label S e ∈ H := (hH _).mpr ((Bonds.mem_inc (graph S) v e).mp he)
    let y : H := ⟨label S e, hm⟩
    exact ⟨y,Finset.mem_univ y,Subtype.ext rfl⟩

theorem parity_readCounts (v : Site) (S : Finset Site) (h : incidentEdges v ⊆ window S)
    (n : Counts (bonds S)) :
    parity v (readCounts (incidentEdges v) S n) = (graph S).boundary n v :=
  parity_reindex v (incidentEdges v) S h (mem_incidentEdges v) n

variable {β : ℝ}

theorem parity_bad_zero (hβ : 0 ≤ β) (A : Bits Site) (v : Site) :
    test β (incidentEdges v) A (fun q => if parity v q = A v then 0 else 1) = 0 := by
  let f := fun q => if parity v q = A v then (0 : ℝ) else 1
  have hf (q) : |f q| ≤ 1 := by unfold f; split <;> simp
  refine tendsto_nhds_unique (finiteTest_tendsto hβ _ A f hf) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_window (incidentEdges v)] with S hS
  symm
  unfold finiteTest observe observedRaw
  suffices (∑' n, mass (graph S) (fun _ => β) A n * f (readCounts (incidentEdges v) S n)) = 0 by
    rw [this,zero_div]
  rw [← tsum_zero (α := ℝ) (β := Counts (bonds S))]
  refine tsum_congr fun n => ?_
  by_cases h : (graph S).boundary n = A
  · simp only [f,parity_readCounts v S hS n,h,if_true,mul_zero]
  · simp [mass,h]

theorem ae_cylinder (hβ : 0 ≤ β) (A : Bits Site) (H : Finset Edge) (P : Counts H → Prop) [DecidablePred P]
    (h : test β H A (fun q => if P q then 0 else 1) = 0) :
    ∀ᵐ n ∂measure β A, P (H.restrict n) := by
  rw [ae_iff]
  have ht := measure_cylinder hβ A H {q | ¬P q}
  refine ht.trans (Eq.trans ?_ (Eq.trans (congrArg ENNReal.ofReal h) ENNReal.ofReal_zero))
  apply congrArg ENNReal.ofReal
  apply congrArg (test β H A)
  funext q
  by_cases hq : P q <;> simp [hq]

theorem ae_parity (hβ : 0 ≤ β) (A : Bits Site) (v : Site) :
    ∀ᵐ n ∂measure β A, boundary n v = A v := by
  exact ae_cylinder hβ A (incidentEdges v) (fun q => parity v q = A v) (parity_bad_zero hβ A v)

theorem ae_boundary (hβ : 0 ≤ β) (A : Bits Site) :
    ∀ᵐ n ∂measure β A, boundary n = A :=
  (ae_all_iff.mpr (ae_parity hβ A)).mono fun _ h => funext h

theorem ae_boundary_probability (hβ : 0 ≤ β) (A : Bits Site) :
    ∀ᵐ n ∂probability β A, boundary n = A := by
  have h := ae_boundary hβ A
  rw [ae_iff] at h ⊢
  rw [probability,Measure.smul_apply,h,smul_zero]

end
end IsingLattice.Cylinder
