import Ising4D.formal.DepletedLimit
import Ising4D.formal.PalmWeights

/-!
# Simultaneous losses on the free lattice

Pass both finite six-square inequalities to the actual spin-derived
laws. The deletion rule is arbitrary inside the sampled component.
Every test in the finite volume uses the full-lattice terminal weights
and the same deletion rule in lattice coordinates.
-/

namespace IsingLattice.Loss

open Filter Finset IsingCurrent IsingCurrent.Ordered IsingCurrent.ConnectedHit
  IsingCurrent.Simultaneous Depleted
open scoped Classical Topology
noncomputable section

variable {β : ℝ}

abbrev Law := Finset Site → ℝ

def hitMass (A : Law) (P : Finset Site) : ℝ :=
  ∑' K, A K * flag (↑P : Set Site) ↑K

def second (C A : Law) : ℝ := ∑' P, C P * (hitMass A P) ^ 2

def total (A B C : Law) : ℝ :=
  second A B + second A C + second B A + second B C + second C A + second C B

abbrev finite (S : Finset Site) (β : ℝ) (a : S) :=
  armLaw (spinGraph S) (fun _ => β) (palmWeight S β) a

theorem flag_lift (S : Finset Site) (P K : Set S) :
    flag (↑(liftCluster S P) : Set Site) ↑(liftCluster S K) = flag P K := by
  simp only [flag,coe_liftCluster,Set.disjoint_image_iff (embedSites S).injective]

theorem hit_lift (S : Finset Site) (β : ℝ) (a : S) (P : Set S) :
    hitMass (finiteArm S β a.val) (liftCluster S P) = hit (finite S β a) P := by
  rw [hitMass,finiteArm_test S β a]
  simp only [flag_lift]
  rfl

theorem second_lift (S : Finset Site) (β : ℝ) (c a : S) :
    second (finiteArm S β c.val) (finiteArm S β a.val) =
      square (finite S β c) (finite S β a) := by
  rw [second,finiteArm_test S β c]
  simp only [hit_lift]
  rfl

theorem total_lift (S : Finset Site) (β : ℝ) (a b c : S) :
    total (finiteArm S β a.val) (finiteArm S β b.val) (finiteArm S β c.val) =
      six (finite S β a) (finite S β b) (finite S β c) := by
  simp only [total,second_lift]
  rfl

theorem hitMass_summable {A : Law} (hn : ∀ K, 0 ≤ A K) (hs : Summable A) (P : Finset Site) :
    Summable (fun K => A K * flag (↑P : Set Site) ↑K) :=
  Summable.of_nonneg_of_le (fun K => mul_nonneg (hn K) (flag_nonneg _ _))
    (fun K => mul_le_of_le_one_right (hn K) (HitSquare.flag_le_one _ _)) hs

theorem hitMass_bounds {A : Law} (hn : ∀ K, 0 ≤ A K) (hs : Summable A)
    (hm : (∑' K, A K) ≤ 1) (P : Finset Site) :
    0 ≤ hitMass A P ∧ hitMass A P ≤ 1 := by
  refine ⟨tsum_nonneg fun K => mul_nonneg (hn K) (flag_nonneg _ _),?_⟩
  refine ((hitMass_summable hn hs P).tsum_le_tsum (fun K => ?_) hs).trans hm
  exact mul_le_of_le_one_right (hn K) (HitSquare.flag_le_one _ _)

theorem finite_hit_bounds (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β))
    (a : Site) (P : Finset Site) :
    0 ≤ hitMass (finiteArm S β a) P ∧ hitMass (finiteArm S β a) P ≤ 1 := by
  refine hitMass_bounds (finiteArm_nonneg S hβ hs a) (finiteArm_summable _ _ _) ?_ P
  rw [finiteArm_mass S hβ]
  exact row_le _ hβ hs _

theorem ordinary_hit_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (P : Finset Site) :
    0 ≤ hitMass (ordinaryLaw β a) P ∧ hitMass (ordinaryLaw β a) P ≤ 1 :=
  hitMass_bounds (ordinaryLaw_nonneg hβ hs a) (ordinaryLaw_summable hβ hs a)
    (ordinaryLaw_mass hβ hs a).tsum_eq.le P

theorem hit_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (P : Finset Site) :
    Tendsto (fun S => hitMass (finiteArm S β a) P) atTop (𝓝 (hitMass (ordinaryLaw β a) P)) := by
  refine finiteArm_bounded hβ hs a (M := 1) ?_ (fun _ => tendsto_const_nhds)
  intro S K
  rw [abs_of_nonneg (flag_nonneg _ _)]
  exact HitSquare.flag_le_one _ _

theorem second_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (c a : Site) :
    Tendsto (fun S => second (finiteArm S β c) (finiteArm S β a)) atTop
      (𝓝 (second (ordinaryLaw β c) (ordinaryLaw β a))) := by
  refine finiteArm_bounded hβ hs c (M := 1) ?_ (fun P => (hit_tendsto hβ hs a P).pow 2)
  intro S P
  have hp := finite_hit_bounds S hβ hs a P
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ hp.1 hp.2

theorem total_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (a b c : Site) :
    Tendsto (fun S => total (finiteArm S β a) (finiteArm S β b) (finiteArm S β c)) atTop
      (𝓝 (total (ordinaryLaw β a) (ordinaryLaw β b) (ordinaryLaw β c))) := by
  have h := second_tendsto hβ hs
  exact (((((h a b).add (h a c)).add (h b a)).add (h b c)).add (h c a)).add (h c b)

def finiteLoss (S : Finset Site) (β : ℝ) (a b : Site) (F : Set Site) : ℝ :=
  (palmRow S β a - palmRow (survive S F) β a) * (palmRow S β b - palmRow (survive S F) β b) +
  (finiteInteraction S β a b - finiteInteraction (survive S F) β a b)

def loss (β : ℝ) (a b : Site) (F : Set Site) : ℝ :=
  (1 - freeRow β a F) * (1 - freeRow β b F) +
  (freeInteraction β a b ∅ - freeInteraction β a b F)

theorem finiteLoss_in (S : Finset Site) (hβ : 0 ≤ β) (a b : S) (F : Set Site) :
    finiteLoss S β a.val b.val F =
    jointDeficit (spinGraph S) (fun _ => β) (palmWeight S β) (palmWeight S β)
      a b (pullback S F) := by
  rw [finiteLoss,palmRow_eq S β a,palmRow_eq S β b,row_in (survive_subset S F) β a,
    row_in (survive_subset S F) β b,full_in S hβ a b,interaction_in (survive_subset S F) hβ a b,
    exterior_survive]
  rfl

theorem finiteLoss_bound (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β))
    (a b : Site) (F : Set Site) : |finiteLoss S β a b F| ≤ 2 := by
  have d (x : Site) : 0 ≤ palmRow S β x - palmRow (survive S F) β x ∧
      palmRow S β x - palmRow (survive S F) β x ≤ 1 :=
    ⟨sub_nonneg.mpr (row_mono (survive_subset S F) hβ hs x),
     (sub_le_self _ (row_nonneg _ hβ hs x)).trans (row_le _ hβ hs x)⟩
  have hp := mul_nonneg (d a).1 (d b).1
  have hq := mul_le_one₀ (d a).2 (d b).1 (d b).2
  have hi := sub_nonneg.mpr (Depleted.interaction_mono (survive_subset S F) hβ hs a b)
  have hj := (sub_le_self (finiteInteraction S β a b)
    (Depleted.interaction_nonneg (survive S F) hβ hs a b)).trans (interaction_le _ hβ hs _ _)
  rw [finiteLoss,abs_of_nonneg (add_nonneg hp hi)]
  linarith only [hq,hj]

theorem loss_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) (F : Set Site) :
    0 ≤ loss β a b F :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (freeRow_bounds hβ hs a F).2)
    (sub_nonneg.mpr (freeRow_bounds hβ hs b F).2))
    (sub_nonneg.mpr (freeInteraction_antitone hβ hs a b (Set.empty_subset F)))

theorem loss_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) (F : Set Site) :
    Tendsto (fun S => finiteLoss S β a b F) atTop (𝓝 (loss β a b F)) := by
  have h (x) := (palmRow_tendsto hβ hs x).sub (row_tendsto hβ hs x F)
  have hi := interaction_tendsto hβ hs a b ∅
  simp only [survive_empty] at hi
  exact ((h a).mul (h b)).add (hi.sub (interaction_tendsto hβ hs a b F))

abbrev Rule := Finset Site → Set Site

def Inside (T : Rule) : Prop := ∀ P, T P ⊆ ↑P

def adapt (S : Finset Site) (T : Rule) (P : Set S) : Set S := pullback S (T (liftCluster S P))

theorem adapt_subset (S : Finset Site) {T : Rule} (hT : Inside T) (P : Set S) :
    adapt S T P ⊆ P := fun x hx => (mem_liftCluster S P x).mp (hT _ hx)

theorem ordinary_in (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β))
    (c a b : S) {T : Rule} (hT : Inside T) :
    2 * (∑' P, finiteArm S β c.val P * finiteLoss S β a.val b.val (T P)) ≤
      total (finiteArm S β a.val) (finiteArm S β b.val) (finiteArm S β c.val) := by
  rw [finiteArm_test S β c,total_lift]
  simp_rw [finiteLoss_in S hβ a b,arm_empty]
  have hw := weight_nonneg hβ hs S
  exact current_six _ _ _ _ _ c a b (fun _ => hβ) hw hw hw (adapt S T) (adapt_subset S hT)

theorem marked_in (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β))
    (c a b : S) {T : Rule} (hT : Inside T) :
    (∑' P, finitePalm S β c.val P * finiteLoss S β a.val b.val (T P)) ≤
      palmRow S β c * total (finiteArm S β a) (finiteArm S β b) (finiteArm S β c) +
      2 * palmRow S β b * second (finiteArm S β a) (finiteArm S β c) +
      2 * palmRow S β a * second (finiteArm S β b) (finiteArm S β c) := by
  rw [finitePalm_test S β c,total_lift,second_lift,second_lift,
    palmRow_eq S β c,palmRow_eq S β b,palmRow_eq S β a]
  simp_rw [finiteLoss_in S hβ a b]
  have hw := weight_nonneg hβ hs S
  exact current_marked_six _ _ _ _ _ c a b (fun _ => hβ) hw hw hw (adapt S T) (adapt_subset S hT)

def mean (A : Law) (f : Finset Site → ℝ) : ℝ := ∑' P, A P * f P

/-- The two terms in eq:ordinarysix include the suppression of the
interaction on the same deleted graph as the two row deficits. -/
theorem ordinary_six_limit (hβ : 0 ≤ β) (hs : Summable (G β))
    (c a b : Site) {T : Rule} (hT : Inside T) :
    2 * mean (ordinaryLaw β c) (fun P => loss β a b (T P)) ≤
      total (ordinaryLaw β a) (ordinaryLaw β b) (ordinaryLaw β c) := by
  have ht := finiteArm_bounded hβ hs c (f := fun S P => finiteLoss S β a b (T P))
    (fun S P => finiteLoss_bound S hβ hs a b (T P)) (fun P => loss_tendsto hβ hs a b (T P))
  refine le_of_tendsto_of_tendsto (ht.const_mul 2) (total_tendsto hβ hs a b c) ?_
  filter_upwards [eventually_site c,eventually_site a,eventually_site b] with S hc ha hb
  exact ordinary_in S hβ hs ⟨c,hc⟩ ⟨a,ha⟩ ⟨b,hb⟩ hT

/-- The common-root law in eq:markedsix is the full-lattice law,
with total mass one established at summable temperature. -/
theorem marked_six_limit (hβ : 0 ≤ β) (hs : Summable (G β))
    (c a b : Site) {T : Rule} (hT : Inside T) :
    mean (palmLaw β c) (fun P => loss β a b (T P)) ≤
      total (ordinaryLaw β a) (ordinaryLaw β b) (ordinaryLaw β c) +
      2 * second (ordinaryLaw β a) (ordinaryLaw β c) +
      2 * second (ordinaryLaw β b) (ordinaryLaw β c) := by
  have ht := finitePalm_bounded hβ hs c (f := fun S P => finiteLoss S β a b (T P))
    (fun S P => finiteLoss_bound S hβ hs a b (T P)) (fun P => loss_tendsto hβ hs a b (T P))
  have hu := ((palmRow_tendsto hβ hs c).mul (total_tendsto hβ hs a b c)).add
    (((palmRow_tendsto hβ hs b).const_mul 2).mul (second_tendsto hβ hs a c))
  have hv := hu.add (((palmRow_tendsto hβ hs a).const_mul 2).mul (second_tendsto hβ hs b c))
  rw [one_mul,mul_one] at hv
  refine le_of_tendsto_of_tendsto ht hv ?_
  filter_upwards [eventually_site c,eventually_site a,eventually_site b] with S hc ha hb
  exact marked_in S hβ hs ⟨c,hc⟩ ⟨a,ha⟩ ⟨b,hb⟩ hT

theorem loss_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) (F : Set Site) :
    |loss β a b F| ≤ 2 :=
  le_of_tendsto' (loss_tendsto hβ hs a b F).abs fun S => finiteLoss_bound S hβ hs a b F

/-- A bound s on each of the six ordinary squares suffices.
No uniformity in temperatures or quantitative estimate of s is assumed. -/
theorem simultaneous (hβ : 0 ≤ β) (hs : Summable (G β))
    (c a b : Site) {T : Rule} (hT : Inside T) {s : ℝ}
    (hab : second (ordinaryLaw β a) (ordinaryLaw β b) ≤ s)
    (hac : second (ordinaryLaw β a) (ordinaryLaw β c) ≤ s)
    (hba : second (ordinaryLaw β b) (ordinaryLaw β a) ≤ s)
    (hbc : second (ordinaryLaw β b) (ordinaryLaw β c) ≤ s)
    (hca : second (ordinaryLaw β c) (ordinaryLaw β a) ≤ s)
    (hcb : second (ordinaryLaw β c) (ordinaryLaw β b) ≤ s) :
    mean (ordinaryLaw β c) (fun P => loss β a b (T P)) ≤ 3*s ∧
    mean (palmLaw β c) (fun P => loss β a b (T P)) ≤ 10*s := by
  have ht : total (ordinaryLaw β a) (ordinaryLaw β b) (ordinaryLaw β c) ≤ 6*s := by
    unfold total
    linarith only [hab,hac,hba,hbc,hca,hcb]
  exact ⟨by linarith only [ht,ordinary_six_limit hβ hs c a b hT],
    by linarith only [ht,hac,hbc,marked_six_limit hβ hs c a b hT]⟩

def ordinaryWeights (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) : PalmWeights (Finset Site) :=
  ⟨ordinaryLaw β a,ordinaryLaw_nonneg hβ hs a,ordinaryLaw_mass hβ hs a⟩

theorem second_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (c a : Site) :
    Summable (fun P => ordinaryLaw β c P * hitMass (ordinaryLaw β a) P ^ 2) := by
  refine (ordinaryWeights hβ hs c).integrable (M := 1) ?_
  intro P
  have hp := ordinary_hit_bounds hβ hs a P
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ hp.1 hp.2

def deficit (β : ℝ) (a : Site) (F : Set Site) : ℝ := 1 - freeRow β a F

theorem deficit_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (F : Set Site) :
    0 ≤ deficit β a F ∧ deficit β a F ≤ 1 :=
  ⟨sub_nonneg.mpr (freeRow_bounds hβ hs a F).2,sub_le_self _ (freeRow_bounds hβ hs a F).1⟩

theorem deficit_abs (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (F : Set Site) :
    |deficit β a F| ≤ 1 := by
  have h := deficit_bounds hβ hs a F
  rw [abs_of_nonneg h.1]
  exact h.2

/-- The two row deficits and the original interaction are explicit.
The two omitted terms combine with a positive sign in the residual. -/
theorem point_identity (β : ℝ) (a b : Site) (F : Set Site) :
    freeApart β a b F = (1 - freeInteraction β a b ∅) -
      (deficit β a F + deficit β b F) + loss β a b F := by
  unfold freeApart deficit loss
  ring

theorem mean_identity (hβ : 0 ≤ β) (hs : Summable (G β)) (c a b : Site) (T : Rule) :
    mean (palmLaw β c) (fun P => freeApart β a b (T P)) =
    (1 - freeInteraction β a b ∅) - (mean (palmLaw β c) (fun P => deficit β a (T P)) +
      mean (palmLaw β c) (fun P => deficit β b (T P))) +
      mean (palmLaw β c) (fun P => loss β a b (T P)) := by
  let W : PalmWeights (Finset Site) := ⟨palmLaw β c,palmLaw_nonneg hβ c,palmLaw_mass hβ hs c⟩
  let D := 1 - freeInteraction β a b ∅
  let f := fun P => deficit β a (T P)
  let g := fun P => deficit β b (T P)
  let R := fun P => loss β a b (T P)
  have hf (P) : |f P| ≤ 1 := deficit_abs hβ hs _ _
  have hg (P) : |g P| ≤ 1 := deficit_abs hβ hs _ _
  have he (P) : |f P + g P| ≤ 2 := by linarith only [abs_add (f P) (g P),hf P,hg P]
  have hd (P) : |D - (f P + g P)| ≤ |D| + 2 := (abs_sub _ _).trans (add_le_add le_rfl (he P))
  have hr (P) : |R P| ≤ 2 := loss_bound hβ hs _ _ _
  change W.avg (fun P => freeApart β a b (T P)) = D - (W.avg f + W.avg g) + W.avg R
  simp_rw [point_identity]
  change W.avg (fun P => D - (f P + g P) + R P) = _
  rw [W.avg_add hd hr,W.avg_sub (fun _ => le_rfl : ∀ _ : Finset Site, |D| ≤ |D|) he,
    W.avg_const,W.avg_add hf hg]

/-- The coefficient in eq:threeprice follows from two separate mean
bounds and the original two-arm price. The simultaneous loss is
bounded by ordinary second moments on the undeleted lattice. -/
theorem three_price (hβ : 0 ≤ β) (hs : Summable (G β))
    (c a b : Site) {T : Rule} (hT : Inside T) {p εa εb εI : ℝ}
    (ha : |mean (palmLaw β c) (fun P => deficit β a (T P)) - p| ≤ εa)
    (hb : |mean (palmLaw β c) (fun P => deficit β b (T P)) - p| ≤ εb)
    (hi : |freeInteraction β a b ∅ - p| ≤ εI) :
    let err := mean (palmLaw β c) (fun P => freeApart β a b (T P)) - (1 - 3*p)
    (-(εa + εb + εI)) ≤ err ∧ err ≤ εa + εb + εI +
      total (ordinaryLaw β a) (ordinaryLaw β b) (ordinaryLaw β c) +
      2 * second (ordinaryLaw β a) (ordinaryLaw β c) +
      2 * second (ordinaryLaw β b) (ordinaryLaw β c) := by
  have hz : 0 ≤ mean (palmLaw β c) (fun P => loss β a b (T P)) :=
    tsum_nonneg fun P => mul_nonneg (palmLaw_nonneg hβ c P) (loss_nonneg hβ hs _ _ _)
  dsimp only
  rw [mean_identity hβ hs c a b T]
  rw [abs_le] at ha hb hi
  constructor
  · linarith only [ha.2,hb.2,hi.2,hz]
  · linarith only [ha.1,hb.1,hi.1,marked_six_limit hβ hs c a b hT]

end
end IsingLattice.Loss
