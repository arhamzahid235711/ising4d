import Ising4D.formal.Exposure
import Ising4D.formal.Spin

/-!
# An exit estimate for the component containing the ghost

Two sourceless currents determine the ghost component K. Mark the
far endpoint of each oriented crossing bond in K and keep the near
connection in its complement. The exact exchange puts two copies of
the depleted propagator on the far side. Bounding one by unity gives
the corresponding disconnection mass in the response identity.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V] [Fintype V]

theorem ghost_exit_le (G : Bonds E V) (J : E → ℝ) (x g a b : V) (hJ : ∀ e, 0 ≤ J e) :
    (∑ K : Set V, clusterMass G J g g K * (if b ∈ K then remaining G J K x a else 0)) ≤
      disconnection G J x a b g := by
  have he (K : Set V) :
      clusterMass G J g g K * (if b ∈ K then remaining G J K x a else 0) =
      (if b ∈ K then clusterMass G J g g K else 0) * remaining G J K x a := by
    by_cases hb : b ∈ K <;> simp [hb]
  simp_rw [he]
  rw [marked_exchange G J g g x a b hJ, disconnection_eq_sum G J x a b g hJ]
  refine sum_le_sum fun K _ => ?_
  have ht : remaining G J K g b ≤ 1 :=
    (remaining_le G J K g b hJ).trans
      ((le_abs_self _).trans (abs_correlation_le_one _ _ _))
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (clusterMass_nonneg G J x a K hJ) ht)
    (remaining_nonneg G J K b g hJ)

theorem ghost_avoid (G : Bonds E V) (J : E → ℝ) (x g : V) (hJ : ∀ e, 0 ≤ J e) :
    (∑ K : Set V, if x ∈ K then 0 else clusterMass G J g g K) =
      1 - correlation G J (pair x g) ^ 2 := by
  have ht := clusterMass_sum G J g g hJ
  rw [pair_self,correlation_zero G J hJ] at ht
  have hv := clusterMass_visit G J g g x
  rw [pair_comm g x, ← sq] at hv
  rw [← ht, ← hv, ← sum_sub_distrib]
  exact sum_congr rfl fun K _ => by by_cases h : x ∈ K <;> simp [h]

theorem disconnection_reverse (G : Bonds E V) (J : E → ℝ) (a x b y : V) :
    disconnection G J a x b y = disconnection G J x a b y := by
  apply add_left_cancel (a := interaction G J a x b y)
  rw [interaction_add_disconnection, interaction_reverse G J a x b y,
    interaction_add_disconnection, pair_comm x a]

omit [Fintype V] in
theorem disconnection_swap (G : Bonds E V) (J : E → ℝ) (a x b y : V) :
    disconnection G J a x b y = disconnection G J b y a x := by
  apply add_left_cancel (a := interaction G J a x b y)
  rw [interaction_add_disconnection, interaction_swap G J a x b y,
    interaction_add_disconnection, mul_comm]

/-- Count each oriented crossing once. The missing-terminal rule
makes the summands vanish if x or the near endpoint belongs to K. -/
def ghostBoundary (G : Bonds E V) (J : E → ℝ) (x : V) (K : Set V) : ℝ :=
  ∑ e, ((if G.right e ∈ K then remaining G J K x (G.left e) else 0) +
        (if G.left e ∈ K then remaining G J K x (G.right e) else 0))

theorem ghost_sum_le (G : Bonds E V) (J : E → ℝ) (x g : V) (hJ : ∀ e, 0 ≤ J e) :
    (∑ K : Set V, clusterMass G J g g K * ghostBoundary G J x K) ≤
      ∑ e, (disconnection G J (G.left e) x (G.right e) g +
            disconnection G J (G.left e) g (G.right e) x) := by
  simp only [ghostBoundary, mul_sum, mul_add]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  rw [sum_add_distrib, disconnection_reverse G J (G.left e) x,
    disconnection_swap G J (G.left e) g, disconnection_reverse G J (G.right e) x]
  exact add_le_add (ghost_exit_le G J x g _ _ hJ) (ghost_exit_le G J x g _ _ hJ)

/-- Any common lower bound for the boundary weight, on the event
that the root is outside the ghost component, gives a lower bound
for the sum in the magnetisation derivative. -/
theorem ghost_lower (G : Bonds E V) (J : E → ℝ) (x g : V) (hJ : ∀ e, 0 ≤ J e)
    {κ : ℝ} (hk : ∀ K : Set V, g ∈ K → x ∉ K → κ ≤ ghostBoundary G J x K) :
    κ * (1 - correlation G J (pair x g) ^ 2) ≤
      ∑ e, (disconnection G J (G.left e) x (G.right e) g +
            disconnection G J (G.left e) g (G.right e) x) := by
  rw [← ghost_avoid G J x g hJ, mul_sum]
  refine le_trans (sum_le_sum ?_) (ghost_sum_le G J x g hJ)
  intro K _
  by_cases hx : x ∈ K
  · have hu (u : V) := remaining_of_deleted G J K x u (Or.inl hx)
    simp [hx,ghostBoundary,hu]
  rw [if_neg hx, mul_comm κ]
  by_cases hm : clusterMass G J g g K = 0
  · simp [hm]
  exact mul_le_mul_of_nonneg_left (hk K (clusterMass_support G J g g K hm).1 hx)
    (clusterMass_nonneg G J g g K hJ)

end
end IsingCurrent
