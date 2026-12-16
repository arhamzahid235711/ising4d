import Ising4D.formal.Hole

/-!
# A specified visit followed by an arbitrary hit

The set-hit estimate for two source pairs is used after switching the
first visit. Taking a singleton gives eq:two with both orders, even when
labels coincide. No division by a source mass is required.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V] [Fintype V]

/-- A first visit and a hit of a deterministic set. -/
theorem visit_then_hit (G : Bonds E V) (J : E → ℝ) (a x u : V) (T : Set V)
    (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (pair a x) 0
      (fun N => Joined G N a u ∧ Touch G N (· ∈ T) a) ≤
    eventMass G J (pair u a) 0 (fun N => Touch G N (· ∈ T) u) *
      correlation G J (pair u x) +
    eventMass G J (pair u x) 0 (fun N => Touch G N (· ∈ T) u) *
      correlation G J (pair u a) := by
  let P := fun N => Touch G N (· ∈ T) u
  let F := fun N => if P N then (1 : ℝ) else 0
  have hf (N) : |F N| ≤ 1 := by unfold F; split <;> simp
  have hswitch :
      eventMass G J (pair a x) 0 (fun N => Joined G N a u ∧ Touch G N (· ∈ T) a) =
      eventMass G J (pair u a) (pair u x) P := by
    have h := weighted_visit G J a x u F hf
    rw [pair_comm a u] at h
    refine Eq.trans ?_ h
    refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    by_cases hjoin : Joined G (n+m) a u
    · have he := touch_iff (· ∈ T) hjoin
      simp only [onTotal, if_pos hjoin, F, P]
      exact if_congr (and_iff_right hjoin |>.trans he) rfl rfl
    · simp [onTotal, hjoin]
  rw [hswitch, eventMass_swap G J (pair u x) 0]
  have ht := set_union_hit G J u a u x T hJ
  have hP : (fun N => Touch G N (· ∈ T) u ∨ Touch G N (· ∈ T) u) = P := by
    funext N
    exact propext or_self_iff
  rw [hP] at ht
  exact ht

/-- Eq. (two), with all four terminal labels allowed to coincide. -/
theorem two_visit (G : Bonds E V) (J : E → ℝ) (a x u v : V) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (pair a x) 0 (fun N => Joined G N a u ∧ Joined G N a v) ≤
    correlation G J (pair a u) * correlation G J (pair u v) * correlation G J (pair v x) +
    correlation G J (pair a v) * correlation G J (pair v u) * correlation G J (pair u x) := by
  have h := visit_then_hit G J a x u {v} hJ
  have he (N : Counts E) (b : V) : Touch G N (· ∈ ({v} : Set V)) b ↔ Joined G N b v := by
    simp [Touch]
  simp only [he, eventMass, one_visit] at h
  refine h.trans_eq ?_
  rw [pair_comm u a, pair_comm v a, pair_comm v u]
  ac_rfl

theorem clusterMass_two_visit (G : Bonds E V) (J : E → ℝ) (a x u v : V)
    (hJ : ∀ e, 0 ≤ J e) :
    (∑ K : Set V, if u ∈ K ∧ v ∈ K then clusterMass G J a x K else 0) ≤
    correlation G J (pair a u) * correlation G J (pair u v) * correlation G J (pair v x) +
    correlation G J (pair a v) * correlation G J (pair v u) * correlation G J (pair u x) := by
  rw [← clusterMass_test G J a x (fun K => u ∈ K ∧ v ∈ K)]
  exact two_visit G J a x u v hJ

end
end IsingCurrent
