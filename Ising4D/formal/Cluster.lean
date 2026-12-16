import Ising4D.formal.Cumulant
import Ising4D.formal.Adaptive
import Mathlib.Data.Fintype.Powerset

/-!
# Distribution of a marked current component

The cluster mass includes the original source correlation. Summing over K
recovers that correlation. Conditioning on the component before switching
retains the correlation on the complement.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- Full component of a in the uncoloured total. -/
def cluster (G : Bonds E V) (N : Counts E) (a : V) : Set V :=
  localCluster G N (fun _ => False) a

theorem mem_cluster (G : Bonds E V) (N : Counts E) (a x : V) :
    x ∈ cluster G N a ↔ Joined G N a x := Iff.rfl

theorem mem_cluster_self (G : Bonds E V) (N : Counts E) (a : V) :
    a ∈ cluster G N a := Joins.refl _ _ _ _

variable [Fintype E] [DecidableEq V]

/-- The paper's W_D^{ax}(K). -/
def clusterMass (G : Bonds E V) (J : E → ℝ) (a x : V) (K : Set V) : ℝ :=
  eventMass G J (pair a x) 0 (fun N => cluster G N a = K)

theorem clusterMass_nonneg (G : Bonds E V) (J : E → ℝ) (a x : V) (K : Set V)
    (hJ : ∀ e, 0 ≤ J e) : 0 ≤ clusterMass G J a x K :=
  eventMass_nonneg _ _ _ _ _ hJ

theorem eventMass_zero (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    {P : Counts E → Prop}
    (h : ∀ n m, G.boundary n = A → G.boundary m = B → ¬ P (n+m)) :
    eventMass G J A B P = 0 := by
  rw [eventMass_congr G J A B (Q := fun _ => False)
    (fun n m hn hm => iff_false_intro (h n m hn hm))]
  simp [eventMass, pairW_eq_tsum, onTotal]

variable [Fintype V]

theorem clusterMass_support (G : Bonds E V) (J : E → ℝ) (a x : V) (K : Set V)
    (h : clusterMass G J a x K ≠ 0) : a ∈ K ∧ x ∈ K := by
  by_contra h'
  apply h
  refine eventMass_zero _ _ _ _ fun n m hn _ hK => ?_
  have hx := (source_joined G n a x hn).mono (show n ≤ n+m from le_self_add)
  exact h' (hK ▸ And.intro (mem_cluster_self G (n+m) a) ((mem_cluster _ _ _ _).mpr hx))

/-- Split an event on the total by the component of a. -/
theorem eventMass_by_cluster (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    (a : V) (P : Counts E → Prop) :
    eventMass G J A B P =
      ∑ K : Set V, eventMass G J A B (fun N => cluster G N a = K ∧ P N) := by
  let f := onTotal P (fun _ _ => 1)
  have h := pairW_by_selection G J J A B (fun n m => cluster G (n+m) a)
    f (fun _ _ _ => 1) (onTotal_one_bound P) (fun _ => ⟨1, fun _ _ => le_of_eq abs_one⟩)
  simp only [mul_one] at h
  refine h.trans (sum_congr rfl fun K _ => ?_)
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  by_cases hk : cluster G (n+m) a = K <;> simp [onTotal, f, hk]

theorem clusterMass_test (G : Bonds E V) (J : E → ℝ) (a x : V)
    (P : Set V → Prop) [DecidablePred P] :
    eventMass G J (pair a x) 0 (fun N => P (cluster G N a)) =
      ∑ K : Set V, if P K then clusterMass G J a x K else 0 := by
  rw [eventMass_by_cluster _ _ _ _ a]
  refine sum_congr rfl fun K _ => ?_
  by_cases hk : P K
  · rw [if_pos hk]
    refine eventMass_congr _ _ _ _ fun n m _ _ => ?_
    exact ⟨And.left, fun h => ⟨h, h.symm ▸ hk⟩⟩
  · rw [if_neg hk]
    exact eventMass_zero _ _ _ _ fun n m _ _ h => hk (h.1 ▸ h.2)

theorem clusterMass_sum (G : Bonds E V) (J : E → ℝ) (a x : V)
    (hJ : ∀ e, 0 ≤ J e) :
    ∑ K : Set V, clusterMass G J a x K = correlation G J (pair a x) := by
  simpa only [eventMass_true, correlation_zero G J hJ, mul_one, if_true] using
    (clusterMass_test G J a x (fun _ => True)).symm

theorem clusterMass_visit (G : Bonds E V) (J : E → ℝ) (a x u : V) :
    (∑ K : Set V, if u ∈ K then clusterMass G J a x K else 0) =
    correlation G J (pair a u) * correlation G J (pair u x) := by
  rw [← clusterMass_test G J a x (fun K => u ∈ K)]
  exact one_visit G J a x u

/-- Fixed-component form of the exposure identity. -/
theorem eventMass_expose (G : Bonds E V) (J : E → ℝ) (A : Bits V) (a b y : V)
    (hJ : ∀ e, 0 ≤ J e) (K : Set V) :
    eventMass G J A (pair b y) (fun N => cluster G N a = K ∧ ¬ Joined G N a b) =
    eventMass G J A 0 (fun N => cluster G N a = K) * remaining G J K b y :=
  cluster_weighted_disconnection G J A a b y hJ K

/-- Eq. (Jdef). An absent terminal zeroes the entire summand even if b=y. -/
theorem disconnection_eq_sum (G : Bonds E V) (J : E → ℝ) (a x b y : V)
    (hJ : ∀ e, 0 ≤ J e) :
    disconnection G J a x b y =
      ∑ K : Set V, clusterMass G J a x K * remaining G J K b y := by
  rw [disconnection, eventMass_by_cluster _ _ _ _ a]
  exact sum_congr rfl fun K _ => eventMass_expose _ _ _ _ _ _ hJ K

end
end IsingCurrent
