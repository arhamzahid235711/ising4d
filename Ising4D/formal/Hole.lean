import Ising4D.formal.Cluster
import Ising4D.formal.Remote

/-!
# Correlation loss after vertex deletion

Under a pair of sourceless currents expose every component meeting U.
The surviving two-point function on the complement has expectation
equal to the mass of the x-component missing U in the xy,empty pair.
Monotonicity and a union bound give eq:hole.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

theorem cluster_disjoint_iff (G : Bonds E V) (N : Counts E) (x : V) (U : Set V) :
    Disjoint (cluster G N x) U ↔ x ∉ reachFrom G N (fun _ => False) U := by
  constructor
  · rintro h ⟨u,hu,hux⟩
    exact Set.disjoint_left.mp h hux.symm hu
  · intro h
    exact Set.disjoint_left.mpr fun u hxu hu => h ⟨u,hu,Joins.symm hxu⟩

variable [Fintype E] [DecidableEq V]

theorem remaining_union (G : Bonds E V) (J : E → ℝ) (S U : Set V) (x y : V)
    (h : ¬ (x ∈ S ∨ y ∈ S)) :
    remaining G J (S ∪ U) x y = remaining G (eraseSites G S J) U x y := by
  obtain ⟨hx,hy⟩ := not_or.mp h
  unfold remaining
  rw [eraseSites_twice]
  have he : (x ∈ S ∪ U ∨ y ∈ S ∪ U) ↔ (x ∈ U ∨ y ∈ U) := by simp [hx,hy]
  by_cases hU : x ∈ U ∨ y ∈ U
  · rw [if_pos (he.mpr hU), if_pos hU]
  · rw [if_neg (mt he.mp hU), if_neg hU]

variable [Fintype V]

/-- Exact avoidance formula, with a random complement on the right. -/
theorem hole_exact (G : Bonds E V) (J : E → ℝ) (U : Set V) (x y : V)
    (hJ : ∀ e, 0 ≤ J e) :
    (∑ K : Set V, if Disjoint K U then clusterMass G J x y K else 0) =
    pairW G J J 0 0 (fun n m =>
      remaining G J (reachFrom G (n+m) (fun _ => False) U) x y) := by
  let S := fun N => reachFrom G N (fun _ => False) U
  have hs : Exposed G (fun n m => S (n+m)) :=
    reachFrom_exposed G (fun _ => False) id (fun _ _ => U) (fun _ _ _ _ => rfl)
  have hc (N : Counts E) : ClosedFor G N (fun _ => False) (· ∈ S N) :=
    reachFrom_closed G N _ U
  have h := right_pair_avoidance G J x y S (fun _ => 1) hJ hs hc (fun _ _ _ _ => rfl)
    (fun _ => le_of_eq abs_one)
  simp only [one_mul] at h
  rw [← clusterMass_test G J x y (fun K => Disjoint K U), eventMass_swap]
  refine Eq.trans ?_ h
  exact eventMass_congr G J 0 (pair x y) (Q := fun N => x ∉ S N)
    fun n m _ _ => cluster_disjoint_iff _ _ _ _

theorem hole_avoid_le (G : Bonds E V) (J : E → ℝ) (U : Set V) (x y : V)
    (hJ : ∀ e, 0 ≤ J e) :
    (∑ K : Set V, if Disjoint K U then clusterMass G J x y K else 0) ≤
    remaining G J U x y := by
  rw [hole_exact G J U x y hJ]
  calc
    _ ≤ pairW G J J 0 0 (fun _ _ => remaining G J U x y) := by
      refine pairW_mono G J J _ _ hJ hJ (fun n m => abs_remaining_le G J x y hJ _)
        (fun _ _ => abs_remaining_le G J x y hJ U) ?_
      intro n m _ _
      exact remaining_antitone G J x y hJ fun u hu => ⟨u,hu,Joins.refl _ _ _ _⟩
    _ = _ := by
      simpa only [one_mul, pairW_empty _ _ _ hJ hJ] using
        pairW_mul_const G J J 0 0 (fun _ _ => 1) (remaining G J U x y)

/-- The last inequality in eq:hole. -/
theorem clusterMass_union_le (G : Bonds E V) (J : E → ℝ) (U : Set V) (x y : V)
    (hJ : ∀ e, 0 ≤ J e) :
    (∑ K : Set V, if ¬ Disjoint K U then clusterMass G J x y K else 0) ≤
    ∑ z ∈ U.toFinset, correlation G J (pair x z) * correlation G J (pair z y) := by
  calc
    _ ≤ ∑ K : Set V, ∑ z ∈ U.toFinset, if z ∈ K then clusterMass G J x y K else 0 := by
      refine sum_le_sum fun K _ => ?_
      have hn (z : V) (_ : z ∈ U.toFinset) :
          0 ≤ if z ∈ K then clusterMass G J x y K else 0 := by
        split
        · exact clusterMass_nonneg _ _ _ _ _ hJ
        · exact le_rfl
      by_cases hd : Disjoint K U
      · rw [if_neg (not_not.mpr hd)]
        exact sum_nonneg hn
      · obtain ⟨z,hz,hU⟩ := Set.not_disjoint_iff.mp hd
        have h := single_le_sum hn (Set.mem_toFinset.mpr hU)
        rw [if_pos hd]
        rwa [if_pos hz] at h
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun z _ => clusterMass_visit G J x y z

/-- Eq. (hole) on arbitrary finite graphs. Deleting either terminal is
permitted, even when the two labels coincide. -/
theorem hole (G : Bonds E V) (J : E → ℝ) (U : Set V) (x y : V)
    (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ correlation G J (pair x y) - remaining G J U x y ∧
    correlation G J (pair x y) - remaining G J U x y ≤
      (∑ K : Set V, if ¬ Disjoint K U then clusterMass G J x y K else 0) ∧
    (∑ K : Set V, if ¬ Disjoint K U then clusterMass G J x y K else 0) ≤
      ∑ z ∈ U.toFinset, correlation G J (pair x z) * correlation G J (pair z y) := by
  refine ⟨sub_nonneg.mpr (remaining_le _ _ _ _ _ hJ), ?_, clusterMass_union_le _ _ _ _ _ hJ⟩
  apply sub_le_iff_le_add.mpr
  refine le_trans ?_ (add_le_add_left (hole_avoid_le G J U x y hJ) _)
  rw [← sum_add_distrib, ← clusterMass_sum _ _ _ _ hJ]
  refine sum_le_sum fun K _ => ?_
  by_cases h : Disjoint K U <;> simp [h]

theorem hole_bound (G : Bonds E V) (J : E → ℝ) (U : Set V) (x y : V)
    (hJ : ∀ e, 0 ≤ J e) :
    correlation G J (pair x y) - remaining G J U x y ≤
      ∑ z ∈ U.toFinset, correlation G J (pair x z) * correlation G J (pair z y) := by
  have h := hole G J U x y hJ
  exact h.2.1.trans h.2.2

theorem remaining_insert_le (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x z : V)
    (hJ : ∀ e, 0 ≤ J e) :
    remaining G J S a x - remaining G J (insert z S) a x ≤
      correlation G J (pair a z) * correlation G J (pair z x) := by
  by_cases h : a ∈ S ∨ x ∈ S
  · rw [remaining_of_deleted G J S a x h]
    exact (sub_nonpos.mpr (remaining_nonneg _ _ _ _ _ hJ)).trans
      (mul_nonneg (correlation_nonneg _ _ _ hJ) (correlation_nonneg _ _ _ hJ))
  have hU : insert z S = S ∪ ({z} : Set V) := by ext v; simp [or_comm]
  rw [hU, remaining_union G J S _ _ _ h]
  let K := eraseSites G S J
  have hK := eraseSites_nonneg G S J hJ
  have h0 : remaining G J S a x = correlation G K (pair a x) := if_neg h
  rw [h0]
  have hz := hole_bound G K {z} a x hK
  rw [Set.toFinset_singleton, sum_singleton] at hz
  exact hz.trans (mul_le_mul (eraseBonds_le G J (incident G S) _ hJ)
    (eraseBonds_le G J (incident G S) _ hJ) (correlation_nonneg G K _ hK)
    (correlation_nonneg G J _ hJ))

end
end IsingCurrent
