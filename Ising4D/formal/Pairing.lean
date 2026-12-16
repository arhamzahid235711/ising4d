import Ising4D.formal.SpinContinuity
import Ising4D.formal.LocalTail

/-!
# A finite-source majorant for the component of one specified vertex

These bounds use the source masses before division by the source
correlations. They are uniform in the finite set of lattice bonds.
The ambient vertex type is arbitrary, so isolated marked vertices are
allowed. An odd site z must see one of the other odd sites in its
component. Switching between them gives a sum over the source set.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V] (G : Bonds E V)

/-- A finite union of components always has even boundary. -/
theorem even_on_closed_finset (n : Counts E) (K : Finset V)
    (hc : ClosedFor G n (fun _ => False) (· ∈ K)) :
    (∑ v ∈ K, G.boundary n v) = 0 := by
  have hv (v : V) : G.boundary n v = ∑ e, ((if v = G.left e then (n e : Fin 2) else 0)
      + (if v = G.right e then (n e : Fin 2) else 0)) := by
    rw [Bonds.boundary, Bonds.inc, sum_filter]
    exact sum_congr rfl fun e _ => endpoint_bit G e v _
  simp_rw [hv]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  by_cases h : 0 < n e
  · simp only [hc e h (by simp)]
    exact bit_twice _
  · simp [Nat.eq_zero_of_not_pos h]

theorem component_hits_source (n : Counts E) (A : Bits V) (P : Finset V) (z : V)
    (hP : ∀ u ∉ P, A u = 0) (hn : G.boundary n = A + site z) :
    ∃ u ∈ P, Joined G n z u := by
  by_contra! h
  let L := insert z (univ.image G.left ∪ univ.image G.right)
  let K := L.filter (Joined G n z)
  have hz : z ∈ K := mem_filter.mpr ⟨mem_insert_self _ _,Joins.refl _ _ _ _⟩
  have hc : ClosedFor G n (fun _ => False) (· ∈ K) := by
    intro e he hi
    have hl : G.left e ∈ L := mem_insert_of_mem (mem_union_left _ (mem_image_of_mem G.left (mem_univ e)))
    have hr : G.right e ∈ L := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem G.right (mem_univ e)))
    simpa only [K,mem_filter,hl,hr,true_and] using component_closed G n z e he hi
  have hw := even_on_closed_finset G n K hc
  have ha : ∑ u ∈ K, A u = 0 :=
    sum_eq_zero fun u hu => hP u fun hm => h u hm (mem_filter.mp hu).2
  rw [hn] at hw
  simp only [Pi.add_apply,sum_add_distrib,site,sum_ite_eq',hz,if_true,ha,zero_add] at hw
  exact one_ne_zero hw

variable (J : E → ℝ)

theorem join_switched (A B : Bits V) (a z : V) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J A B (fun N => Joined G N a z) ≤
      correlation G J (A + pair a z) * correlation G J (B + pair a z) := by
  have ht := path_switch G J J (fun _ => False) A B a z (fun _ _ => 1)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
  rw [eventMass,ht,← eventMass_true]
  exact eventMass_mono G J _ _ hJ (fun _ _ _ _ _ => trivial)

/-- First step of the usual spin pairing bound. Repeated labels and
the degenerate case z ∈ P require no exceptions. -/
theorem pairing_bound (A : Bits V) (P : Finset V) (z : V)
    (hJ : ∀ e, 0 ≤ J e) (hP : ∀ u ∉ P, A u = 0) :
    correlation G J (A + site z) ≤ ∑ u ∈ P, correlation G J (pair z u) := by
  have h := eventMass_cover G J (A + site z) 0 hJ (fun _ => True)
    (fun u N => Joined G N z u) P
    (fun n m hn hm _ => component_hits_source G (n+m) A P z hP
      (by rw [Bonds.boundary_add,hn,hm,add_zero]))
  rw [eventMass_true,correlation_zero _ _ hJ,mul_one] at h
  refine h.trans (sum_le_sum fun u _ => ?_)
  have hj := join_switched G J (A + site z) 0 z u hJ
  rw [zero_add] at hj
  exact hj.trans (mul_le_of_le_one_left (correlation_nonneg _ _ _ hJ) (correlation_le_one _ _ _ hJ))

end
end IsingCurrent

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Filter
open scoped Topology Classical

variable {β : ℝ} {P : Finset Site} {A : Bits Site}

/-- The source carrier enlarged by the marked vertex a. -/
def sourceRows (β : ℝ) (P : Finset Site) (a z : Site) : ℝ :=
  ∑ u ∈ insert a P, G β (z-u)

theorem finiteCorr_sourceRows (hβ : 0 ≤ β) (hA : Supported A P) (S : Finset Site) (a z : Site) :
    finiteCorr S β (A + pair a z) ≤ sourceRows β P a z := by
  have hs : Supported (A + site a) (insert a P) := by
    intro u hu
    rw [mem_insert, not_or] at hu
    simp only [Pi.add_apply,site,if_neg hu.1,hA u hu.2,add_zero]
  rw [pair,← add_assoc]
  refine (pairing_bound (graph S) (fun _ => β) _ _ z (fun _ => hβ) hs).trans ?_
  refine sum_le_sum fun u _ => ?_
  rw [IsingCurrent.pair_comm z u]
  exact finiteCorr_pair_le S hβ le_rfl u z

theorem freeCorr_sourceRows (hβ : 0 ≤ β) (hA : Supported A P) (a z : Site) :
    freeCorr β (A + pair a z) ≤ sourceRows β P a z :=
  le_of_tendsto (finiteCorr_tendsto hβ _) (Eventually.of_forall fun S =>
    finiteCorr_sourceRows hβ hA S a z)

theorem sourceRows_nonneg (hβ : 0 ≤ β) (P : Finset Site) (a z : Site) :
    0 ≤ sourceRows β P a z :=
  sum_nonneg fun _ _ => G_nonneg hβ _

theorem sourceRows_summable (hs : Summable (G β)) (P : Finset Site) (a : Site) :
    Summable (sourceRows β P a) := by
  exact summable_sum fun u _ => G_row_summable hs u

theorem finite_join_sourceRows (hβ : 0 ≤ β) (hA : Supported A P) (S : Finset Site)
    (B : Bits Site) (a z : Site) :
    eventMass (graph S) (fun _ => β) A B (fun N => Joined (graph S) N a z) ≤
      sourceRows β P a z := by
  refine (join_switched _ _ _ _ _ _ (fun _ => hβ)).trans ?_
  exact (mul_le_of_le_one_right (finiteCorr_nonneg S hβ _) (finiteCorr_le_one S hβ _)).trans
    (finiteCorr_sourceRows hβ hA S a z)

end
end IsingLattice
