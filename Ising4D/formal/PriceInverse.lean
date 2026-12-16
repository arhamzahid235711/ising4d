import Ising4D.formal.PriceEstimate
import Ising4D.formal.TrailPair

/-!
# Transferring one reciprocal to local mark observations

Whole components truncated at a small box can be recovered in a
larger observation except on a detour. The estimate is additive
in the two detour masses. The marked site lies in every relevant
intersection, so taking reciprocals is legitimate on support.
-/

namespace IsingCurrent.Price

noncomputable section

open CurrentSwitch Finset Ordered HitSquare Trail Detector ConnectedHit
open scoped Classical

variable {V : Type*} [Fintype V]

theorem price_comm (P Q : Set V) : price P Q = price Q P := by
  unfold price HitSquare.count
  simp only [mul_comm]

def cutInverse (ρ : Set V → ℝ) (D : Set V) : ℝ :=
  integral ρ (fun K => integral ρ (fun L => price (K ∩ D) (L ∩ D)))

theorem inverse_swap (ρ ν : Set V → ℝ) (F : Set V → Set V → ℝ) :
    integral ρ (fun K => integral ν (F K)) =
      integral ν (fun L => integral ρ (fun K => F K L)) := by
  simp only [integral,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem integral_slack (ρ : Set V → ℝ) (f g : Set V → ℝ) {δ : ℝ}
    (hρ : ∀ K, 0 ≤ ρ K) (hm : (∑ K, ρ K) ≤ 1) (hδ : 0 ≤ δ)
    (he : ∀ K, ρ K ≠ 0 → f K ≤ g K + δ) :
    integral ρ f ≤ integral ρ g + δ := by
  apply le_trans _ (add_le_add le_rfl (mul_le_of_le_one_left hδ hm))
  rw [integral,integral,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun K _ => ?_
  by_cases hk : ρ K = 0
  · simp [hk]
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (he K hk) (hρ K)

theorem pair_inverse_transfer (ρ ν : Set V → ℝ) (a : V) (D : Set V) {δ : ℝ}
    (hρ : ∀ K, 0 ≤ ρ K) (hm : (∑ K, ρ K) ≤ 1) (hν : ∀ K, 0 ≤ ν K)
    (hn : (∑ K, ν K) ≤ 1) (hδ : 0 ≤ δ)
    (hr : ∀ K, ρ K ≠ 0 → a ∈ K) (hs : ∀ K, ν K ≠ 0 → a ∈ K) (ha : a ∈ D)
    (he : ∀ K, a ∈ K → singleInverse ν K ≤
      integral ρ (fun L => price (L ∩ D) K) + δ) :
    pairInverse ν ≤ cutInverse ρ D + 2*δ := by
  have hh (K) : integral ν (price K) = singleInverse ν K :=
    congrArg (integral ν) (funext fun L => price_comm K L)
  have h₁ := integral_slack ν (fun K => integral ν (price K))
    (fun K => integral ρ (fun L => price (L ∩ D) K)) hν hn hδ (fun K hk => by
      dsimp only
      rw [hh]
      exact he K (hs K hk))
  rw [inverse_swap ν ρ (fun K L => price (L ∩ D) K)] at h₁
  have h₂ := integral_slack ρ (fun K => integral ν (price (K ∩ D)))
    (fun K => integral ρ (fun L => price (K ∩ D) (L ∩ D))) hρ hm hδ (fun K hk => by
      dsimp only
      rw [hh]
      exact (he (K ∩ D) ⟨hr K hk,ha⟩).trans_eq (congrArg (· + δ)
        (congrArg (integral ρ) (funext fun L => price_comm (L ∩ D) (K ∩ D)))))
  exact h₁.trans ((add_le_add h₂ le_rfl).trans_eq (by unfold cutInverse; ring))

variable {E : Type*} [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ) (a : V) (h : V → ℝ)

theorem remote_root (k : V → ℝ) (O : E → Prop) (K : Set V) (hk : remote G J a h k O K ≠ 0) :
    a ∈ K := by
  by_contra hn
  apply hk
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  apply mul_eq_zero_of_right
  apply eventMass_zero
  intro n m _ _ he
  exact hn (he ▸ Joins.refl _ _ _ _)

theorem remote_whole : remote G J a h h (fun _ => False) = marked (clusterMass G J) h a := by
  funext K
  unfold marked
  simp only [current_marked_cluster]
  rfl

theorem single_cut (r : V → ℕ) (n m : ℕ) (ha : r a ≤ n) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (P : Set V) (hp : a ∈ P) :
    singleInverse (remote G J a h h (above G r m)) P ≤
      integral (marked (clusterMass G J) h a) (fun K => price (K ∩ {z | r z ≤ n}) P) +
        pairMissMass G J J ∅ ∅ a h h r n m := by
  let D := {z | r z ≤ n}
  let H := fun N => localCluster G N (above G r m) a
  let K := fun N => cluster G N a
  let F := fun u v => price (K (u+v) ∩ D) P
  let T := eventTest (fun u v => Miss G (u+v) a r n m)
  have hf (u v) : |F u v| ≤ 1 :=
    (abs_of_nonneg (price_bounds _ _).1).trans_le (price_bounds _ _).2
  have ht (u v) : |T u v| ≤ 1 := eventTest_bound _ _ _
  have he (u v) : price (H (u+v)) P ≤ F u v + T u v := by
    by_cases hx : Miss G (u+v) a r n m
    · apply (price_bounds _ _).2.trans
      exact le_add_of_nonneg_of_le (price_bounds _ _).1 (by simp [T,eventTest,hx])
    rw [show T u v = 0 by simp [T,eventTest,hx],add_zero]
    exact price_local (fun z hz => by_contra fun hn => hx ⟨z,hz.2,hz.1,hn⟩)
      Set.Subset.rfl (Set.not_disjoint_iff.mpr ⟨a,hp,mem_cluster_self _ _ _,ha⟩)
  rw [singleInverse,← remote_whole,remote_integral,remote_integral]
  simp only [average,pairMissMass,terminalWeight,Set.mem_empty_iff_false,or_self,if_false,
    ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hh x) (hh y))
  change _ ≤ pairW G J J (pair a x) (pair a y) F + pairW G J J (pair a x) (pair a y) T
  rw [← pairW_add _ _ _ _ _ _ _ hf ht]
  exact pairW_mono _ _ _ _ _ hJ hJ
    (fun _ _ => (abs_of_nonneg (price_bounds _ _).1).trans_le (price_bounds _ _).2)
    (fun u v => (abs_add_le _ _).trans (add_le_add (hf u v) (ht u v)))
    (fun u v _ _ => he u v)


theorem pair_cut (r : V → ℕ) (n m : ℕ) (ha : r a ≤ n) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hm : ConnectedHit.amount G J h a ∅ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : pairMissMass G J J ∅ ∅ a h h r n m ≤ δ) :
    pairInverse (remote G J a h h (above G r m)) ≤
      cutInverse (marked (clusterMass G J) h a) {z | r z ≤ n} + 2*δ := by
  rw [← remote_whole]
  refine pair_inverse_transfer _ _ a _ (remote_nonneg _ _ _ _ _ _ hJ hh hh)
    (remote_unit G J a h _ hJ hh hm) (remote_nonneg _ _ _ _ _ _ hJ hh hh)
    (remote_unit G J a h _ hJ hh hm) hδ (remote_root _ _ _ _ _ _)
    (remote_root _ _ _ _ _ _) ha (fun P hp => ?_)
  rw [remote_whole]
  exact (single_cut G J a h r n m ha hJ hh P hp).trans (add_le_add le_rfl he)

end
end IsingCurrent.Price
