import Ising4D.formal.LatticeLoss

/-!
# The lattice interaction as a mean response to one ordinary arm

This gives a summable majorant in the separation of the roots. The
argument uses the exact ordinary visit probability and finite sums
of indicators. No probability estimate on large intersections is
needed to justify taking the sum that defines the coupling.
-/

namespace IsingLattice.Depleted

open Filter Finset IsingCurrent CurrentSwitch IsingCurrent.Ordered
  IsingCurrent.ConnectedHit IsingCurrent.Simultaneous Loss
open scoped Classical Topology
noncomputable section

variable {β : ℝ}

/-- Cost of the removed part of one row, before taking a free limit. -/
def finiteDeficit (S : Finset Site) (β : ℝ) (a : Site) (F : Set Site) : ℝ :=
  palmRow S β a - palmRow (survive S F) β a

theorem finiteDeficit_in (S : Finset Site) (β : ℝ) (a : S) (P : Set S) :
    finiteDeficit S β a.val ↑(liftCluster S P) =
    amount (spinGraph S) (fun _ => β) (palmWeight S β) a ∅ -
    amount (spinGraph S) (fun _ => β) (palmWeight S β) a P := by
  rw [finiteDeficit,palmRow_eq S β a,row_in (survive_subset S _) β a,exterior_survive,pullback_lift]
  rfl

theorem finiteDeficit_bounds (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β))
    (a : Site) (F : Set Site) :
    0 ≤ finiteDeficit S β a F ∧ finiteDeficit S β a F ≤ 1 :=
  ⟨sub_nonneg.mpr (row_mono (survive_subset S F) hβ hs a),
    (sub_le_self _ (row_nonneg _ hβ hs a)).trans (row_le _ hβ hs a)⟩

theorem finiteDeficit_abs (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β))
    (a : Site) (F : Set Site) : |finiteDeficit S β a F| ≤ 1 := by
  have h := finiteDeficit_bounds S hβ hs a F
  rw [abs_of_nonneg h.1]
  exact h.2

theorem finiteDeficit_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (F : Set Site) :
    Tendsto (fun S => finiteDeficit S β a F) atTop (𝓝 (deficit β a F)) :=
  (palmRow_tendsto hβ hs a).sub (row_tendsto hβ hs a F)

theorem deficit_le_hit (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (K : Finset Site) :
    deficit β a ↑K ≤ hitMass (ordinaryLaw β a) K := by
  refine le_of_tendsto_of_tendsto (finiteDeficit_tendsto hβ hs a ↑K) (hit_tendsto hβ hs a K) ?_
  filter_upwards [eventually_ge_atTop K, eventually_site a] with S hK ha
  obtain ⟨P,rfl⟩ := liftCluster_range S K hK
  let A : S := ⟨a,ha⟩
  rw [finiteDeficit_in S β A P,hit_lift S β A P]
  have hh (e : bonds S) : 0 ≤ (fun _ => β) e := hβ
  exact deficit_le (arm_positive _ _ _ _ hh (weight_nonneg hβ hs S))
    (arm_avoiding _ _ _ _ hh (weight_nonneg hβ hs S)) (arm_total (spinGraph S)
      (fun _ => β) (palmWeight S β) A hh) P

theorem finite_response (S : Finset Site) (hβ : 0 ≤ β) (a b : S) :
    (∑' P, finiteArm S β a.val P * finiteDeficit S β b.val ↑P) =
      finiteInteraction S β a.val b.val := by
  rw [finiteArm_test S β a,full_in S hβ a b,encounters,Triple.after_empty]
  simp_rw [finiteDeficit_in S β b,arm_empty]
  refine encounter_eq (remaining (spinGraph S) (fun _ => β))
    (clusterMass (spinGraph S) (fun _ => β)) (palmWeight S β) (palmWeight S β) b a
    (interaction (spinGraph S) (fun _ => β)) ?_ ?_
  · intro x y
    rw [remaining_empty]
    exact clusterMass_sum _ _ _ _ (fun _ => hβ)
  · intro p x q y
    rw [remaining_empty,remaining_empty,← disconnection_eq_sum _ _ _ _ _ _ (fun _ => hβ)]
    exact interaction_add_disconnection _ _ _ _ _ _

/-- Actual lattice response to a component at a from an independent
supplemented arm, with the designated row at b. -/
theorem freeInteraction_response (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) :
    freeInteraction β a b ∅ =
      mean (ordinaryLaw β a) (fun P => deficit β b ↑P) := by
  have hl := finiteArm_bounded hβ hs a (f := fun S P => finiteDeficit S β b ↑P)
    (fun S P => finiteDeficit_abs S hβ hs _ _) (fun P => finiteDeficit_tendsto hβ hs _ _)
  have ht := interaction_tendsto hβ hs a b ∅
  simp only [survive_empty] at ht
  apply tendsto_nhds_unique ht
  refine hl.congr' ?_
  filter_upwards [eventually_site a,eventually_site b] with S ha hb
  exact finite_response S hβ ⟨a,ha⟩ ⟨b,hb⟩

theorem visit_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (a v : Site) :
    Summable (fun P => ordinaryLaw β a P * (if v ∈ P then 1 else 0)) := by
  refine (ordinaryWeights hβ hs a).integrable (M := 1) ?_
  intro P
  split <;> simp

theorem hit_union_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (K : Finset Site) :
    hitMass (ordinaryLaw β a) K ≤ ∑ v ∈ K, G β (v-a) := by
  let f := fun v P => ordinaryLaw β a P * (if v ∈ P then 1 else 0)
  have hf (v : Site) (_ : v ∈ K) : Summable (f v) := visit_summable hβ hs a v
  have he (v) : G β (v-a) = ∑' P, f v P := (ordinaryLaw_visit hβ hs a v).symm
  simp_rw [he]
  rw [← Summable.tsum_finsetSum hf]
  refine (hitMass_summable (ordinaryLaw_nonneg hβ hs a) (ordinaryLaw_summable hβ hs a) K).tsum_le_tsum
    (fun P => ?_) (summable_sum hf)
  have hn (v : Site) (_ : v ∈ K) : 0 ≤ f v P := by
    unfold f
    apply mul_nonneg (ordinaryLaw_nonneg hβ hs a P)
    split <;> simp
  rw [flag]
  split
  · rw [mul_zero]
    exact sum_nonneg hn
  · rename_i h
    obtain ⟨v,hp,hk⟩ := Set.not_disjoint_iff.mp h
    simpa only [f,if_pos (show v ∈ P from hp)] using single_le_sum hn hk

theorem partial_size (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site)
    (T : Finset (Finset Site)) :
    ∑ P ∈ T, ordinaryLaw β a P * (P.card : ℝ) ≤ chi β := by
  let U := T.biUnion id
  let f := fun P v => ordinaryLaw β a P * (if v ∈ P then 1 else 0)
  have hn (P v) : 0 ≤ f P v := by
    unfold f
    apply mul_nonneg (ordinaryLaw_nonneg hβ hs a P)
    split <;> simp
  have he (P) (hp : P ∈ T) : ordinaryLaw β a P * (P.card : ℝ) = ∑ v ∈ U, f P v := by
    have hsub : P ⊆ U := subset_biUnion_of_mem id hp
    rw [← sum_subset hsub (show ∀ x ∈ U, x ∉ P → f P x = 0 from
      fun x _ hx => by simp [f,hx])]
    rw [sum_congr rfl (show ∀ v ∈ P, f P v = ordinaryLaw β a P from
      fun v hv => by simp [f,hv]),sum_const,nsmul_eq_mul,mul_comm]
  rw [sum_congr rfl he,sum_comm,← G_row_tsum β a]
  refine le_trans ?_ ((G_row_summable hs a).sum_le_tsum U fun v _ => G_nonneg hβ _)
  refine sum_le_sum fun v _ => ?_
  rw [← ordinaryLaw_visit hβ hs a v]
  exact (visit_summable hβ hs a v).sum_le_tsum T (fun P _ => hn P v)

theorem size_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    Summable (fun P => ordinaryLaw β a P * (P.card : ℝ)) :=
  summable_of_sum_le (fun P => mul_nonneg (ordinaryLaw_nonneg hβ hs a P) (Nat.cast_nonneg _))
    (partial_size hβ hs a)

theorem size_le (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    (∑' P, ordinaryLaw β a P * (P.card : ℝ)) ≤ chi β :=
  (size_summable hβ hs a).tsum_le_of_sum_le (partial_size hβ hs a)

theorem deficit_sum_le (hβ : 0 ≤ β) (hs : Summable (G β)) (P B : Finset Site) :
    ∑ b ∈ B, deficit β b ↑P ≤ (P.card : ℝ) * chi β := by
  refine (sum_le_sum fun b _ => (deficit_le_hit hβ hs b P).trans (hit_union_sum hβ hs b P)).trans ?_
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun v _ => ?_
  have he (b) : G β (v-b) = G β (b-v) := by rw [← G_neg hβ (v-b),neg_sub]
  simp_rw [he]
  rw [← G_row_tsum β v]
  exact (G_row_summable hs v).sum_le_tsum B fun _ _ => G_nonneg hβ _

theorem partial_interaction (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (B : Finset Site) :
    ∑ b ∈ B, freeInteraction β a b ∅ ≤ (chi β)^2 := by
  let f := fun b P => ordinaryLaw β a P * deficit β b ↑P
  have hf (b) (_ : b ∈ B) : Summable (f b) :=
    (ordinaryWeights hβ hs a).integrable (fun P => deficit_abs hβ hs b ↑P)
  have he (b) : freeInteraction β a b ∅ = ∑' P, f b P := freeInteraction_response hβ hs a b
  simp_rw [he]
  rw [← Summable.tsum_finsetSum hf,sq]
  have hl := mul_le_mul_of_nonneg_right (size_le hβ hs a) (zero_le_one.trans (chi_ge_one hβ hs))
  rw [← tsum_mul_right] at hl
  refine ((summable_sum hf).tsum_le_tsum (fun P => ?_) ((size_summable hβ hs a).mul_right (chi β))).trans hl
  simp only [f,← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (deficit_sum_le hβ hs P B) (ordinaryLaw_nonneg hβ hs a P)

theorem freeInteraction_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    Summable (fun b => freeInteraction β a b ∅) :=
  summable_of_sum_le (fun b => (freeInteraction_bounds hβ hs a b ∅).1)
    (partial_interaction hβ hs a)

theorem freeInteraction_tsum_le (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    (∑' b, freeInteraction β a b ∅) ≤ (chi β)^2 :=
  (freeInteraction_summable hβ hs a).tsum_le_of_sum_le (partial_interaction hβ hs a)

/-- The size identity also confirms the full-row normalisation. -/
theorem size_eq (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    (∑' P, ordinaryLaw β a P * (P.card : ℝ)) = chi β := by
  refine le_antisymm (size_le hβ hs a) ?_
  rw [← G_row_tsum β a]
  refine (G_row_summable hs a).tsum_le_of_sum_le ?_
  intro U
  let f := fun v P => ordinaryLaw β a P * (if v ∈ P then 1 else 0)
  have hf (v : Site) (_ : v ∈ U) : Summable (f v) := visit_summable hβ hs a v
  have he (v) : G β (v-a) = ∑' P, f v P := (ordinaryLaw_visit hβ hs a v).symm
  simp_rw [he]
  rw [← Summable.tsum_finsetSum hf]
  refine (summable_sum hf).tsum_le_tsum (fun P => ?_) (size_summable hβ hs a)
  simp only [f,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (ordinaryLaw_nonneg hβ hs a P)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card fun v hv => (mem_filter.mp hv).2)

end
end IsingLattice.Depleted
