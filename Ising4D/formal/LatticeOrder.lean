import Ising4D.formal.OrdinaryResponse
import Ising4D.formal.PalmArms
import Mathlib.Order.PiLex

/-!
# Both ordered charges in the lattice spin model

First pass the full response of the marked component to the lattice.
Only then split the response by the lexicographic order on sites. This
avoids needing uniform control of an order truncated at a free boundary.
-/

namespace IsingLattice.Charges

open Filter Finset IsingCurrent CurrentSwitch IsingCurrent.Ordered
  IsingCurrent.ConnectedHit IsingCurrent.Simultaneous Depleted Loss
open scoped Classical Topology
noncomputable section

variable {β : ℝ}

theorem finite_exchange (S : Finset Site) (hβ : 0 ≤ β) (o a : S) :
    (∑' P, finitePalm S β o.val P * palmRow (survive S ↑P) β a.val) =
    (∑' L, finiteArm S β a.val L * palmRow (survive S ↑L) β o.val ^ 2) := by
  rw [finitePalm_test S β o,finiteArm_test S β a]
  have h (P : Set S) (b : S) :
      palmRow (survive S ↑(liftCluster S P)) β b.val =
        amount (spinGraph S) (fun _ => β) (palmWeight S β) b P := by
    rw [row_in (survive_subset S _) β b,exterior_survive,pullback_lift]
  simp_rw [h,arm_empty]
  exact summed_exchange (remaining (spinGraph S) (fun _ => β))
    (clusterMass (spinGraph S) (fun _ => β)) (palmWeight S β) (palmWeight S β) o a
    (remaining_comm _ _) (fun x y b z v => marked_exchange _ _ x y b z v (fun _ => hβ))

/-- Exchange the marked component at o with the ordinary component at a.
The remaining row is squared on that same depleted graph. -/
theorem exchange (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site) :
    mean (palmLaw β o) (fun P => freeRow β a ↑P) =
    mean (ordinaryLaw β a) (fun L => freeRow β o ↑L ^ 2) := by
  have ha (S P : Finset Site) : |palmRow (survive S ↑P) β a| ≤ 1 := by
    rw [abs_of_nonneg (row_nonneg _ hβ hs _)]
    exact row_le _ hβ hs _
  have ho (S L : Finset Site) : |palmRow (survive S ↑L) β o ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (row_nonneg _ hβ hs _) (row_le _ hβ hs _)
  have ht := finitePalm_bounded hβ hs o ha (fun P => row_tendsto hβ hs a ↑P)
  have hu := finiteArm_bounded hβ hs a ho (fun L => (row_tendsto hβ hs o ↑L).pow 2)
  apply tendsto_nhds_unique ht
  refine hu.congr' ?_
  filter_upwards [eventually_site o,eventually_site a] with S ho' ha'
  exact (finite_exchange S hβ ⟨o,ho'⟩ ⟨a,ha'⟩).symm

def squareDeficit (β : ℝ) (a o : Site) : ℝ :=
  mean (ordinaryLaw β a) (fun L => deficit β o ↑L ^ 2)

theorem squareDeficit_le (hβ : 0 ≤ β) (hs : Summable (G β)) (a o : Site) :
    squareDeficit β a o ≤ second (ordinaryLaw β a) (ordinaryLaw β o) := by
  have hf (L : Finset Site) : |deficit β o ↑L ^ 2| ≤ 1 := by
    have h := deficit_bounds hβ hs o ↑L
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ h.1 h.2
  refine ((ordinaryWeights hβ hs a).integrable hf).tsum_le_tsum (fun L => ?_)
    (second_summable hβ hs a o)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (deficit_bounds hβ hs o ↑L).1
    (deficit_le_hit hβ hs o L) 2) (ordinaryLaw_nonneg hβ hs a L)

/-- The matching total before allocating either share. -/
theorem matching (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site) :
    mean (palmLaw β o) (fun P => deficit β a ↑P) =
      2 * freeInteraction β a o ∅ - squareDeficit β a o := by
  let W := Cylinder.palmWeights hβ hs o
  let A := ordinaryWeights hβ hs a
  let f := fun L : Finset Site => deficit β o ↑L
  let g := fun P : Finset Site => freeRow β a ↑P
  have hg (P) : |g P| ≤ 1 := by
    have h := freeRow_bounds hβ hs a ↑P
    rw [abs_of_nonneg (show 0 ≤ g P from h.1)]
    exact h.2
  have hf (L) : |f L| ≤ 1 := deficit_abs hβ hs _ _
  have hf2 (L) : |2 * f L| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_of_le_one_right (by norm_num) (hf L)
  have hf3 (L) : |f L ^ 2| ≤ 1 := by
    have h := deficit_bounds hβ hs o ↑L
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ h.1 h.2
  have h1 : ∀ _ : Finset Site, |(1:ℝ)| ≤ 1 := fun _ => le_of_eq abs_one
  have hq (L : Finset Site) : |freeRow β o ↑L ^ 2| ≤ 1 := by
    have h := freeRow_bounds hβ hs o ↑L
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ h.1 h.2
  rw [freeInteraction_response hβ hs]
  change W.avg (fun P => 1 - g P) = 2 * A.avg f - A.avg (fun L => f L ^ 2)
  have he : W.avg g = A.avg (fun L => freeRow β o ↑L ^ 2) := exchange hβ hs o a
  rw [W.avg_sub h1 hg,W.avg_const,he,← A.avg_mul,← A.avg_sub hf2 hf3,
    ← A.avg_const 1,← A.avg_sub h1 hq]
  refine congrArg A.avg (funext fun L => ?_)
  simp only [f,deficit]
  ring

/-- A one-site deletion costs at most the original spin correlation.
This holds for arbitrary pre-existing holes, including an infinite set. -/
theorem insertion (hβ : 0 ≤ β) (hs : Summable (G β)) (a z : Site) (F : Set Site) :
    freeRow β a F - freeRow β a (insert z F) ≤ G β (z-a) := by
  refine le_of_tendsto ((row_tendsto hβ hs a F).sub (row_tendsto hβ hs a (insert z F))) ?_
  filter_upwards [eventually_site a,eventually_site z] with S ha hz
  let A : S := ⟨a,ha⟩
  let Z : S := ⟨z,hz⟩
  have he : pullback S (insert z F) = insert Z (pullback S F) := by
    ext x
    simp only [pullback,Set.mem_setOf_eq,Set.mem_insert_iff]
    exact or_congr ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩ Iff.rfl
  rw [row_in (survive_subset S F) β A,row_in (survive_subset S _) β A,exterior_survive,
    exterior_survive,he]
  have ht := palm_row_le S hβ hs Z
  let J := fun (_ : bonds S) => β
  let R := remaining (spinGraph S) J
  let H := palmWeight S β
  let K := pullback S F
  have hb : row R H A K - row R H A (insert Z K) ≤
      correlation (spinGraph S) J (pair A Z) * row R H Z ∅ := by
    rw [row,row,row,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sub, mul_left_comm,show R ∅ Z x = correlation _ J (pair Z x) from remaining_empty _ _ _ _]
    exact mul_le_mul_of_nonneg_left (remaining_insert_le _ _ _ _ _ _ (fun _ => hβ))
      (weight_nonneg hβ hs S x)
  refine hb.trans ((mul_le_of_le_one_right (correlation_nonneg _ _ _ (fun _ => hβ)) ht).trans ?_)
  rw [palm_spin_pair]
  exact finiteCorr_pair_le _ hβ le_rfl _ _

/-- The order is precisely the coordinate order of the paper. -/
abbrev siteOrder : LinearOrder Site :=
  let o := LinearOrder.lift' (fun x : Site => toLex x) toLex.injective
  { o with
    toDecidableEq := inferInstance
    toOrd := ⟨fun x y => @compareOfLessAndEq Site x y o.toLT (o.toDecidableLT x y) inferInstance⟩
    compare_eq_compareOfLessAndEq := by intros; rfl }

attribute [local instance 2000] siteOrder
local instance (priority := 3000) : LT Site := siteOrder.toLT
local instance (priority := 3000) : DecidableLT Site := siteOrder.toDecidableLT

def earlier (o : Site) (P : Finset Site) : Set Site := ↑(prior P o)

theorem mem_earlier (o z : Site) (P : Finset Site) :
    z ∈ earlier o P ↔ z ∈ P ∧ ∃ i, (∀ j, j < i → z j = o j) ∧ z i < o i := by
  rw [earlier,prior,mem_coe,mem_filter]
  rfl

def first (β : ℝ) (o a : Site) (P : Finset Site) : ℝ :=
  ∑ z ∈ P with z < o, charge (freeRow β a) P z

def center (β : ℝ) (o a : Site) (P : Finset Site) : ℝ :=
  if o ∈ P then charge (freeRow β a) P o else 0

def last (β : ℝ) (o a : Site) (P : Finset Site) : ℝ :=
  ∑ z ∈ P with o < z, charge (freeRow β a) P z

theorem first_eq (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site) (P : Finset Site) :
    first β o a P = deficit β a (earlier o P) := by
  rw [first,before_telescope,freeRow_empty hβ hs]
  rfl

theorem split (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site) (P : Finset Site) :
    first β o a P + center β o a P + last β o a P = deficit β a ↑P := by
  rw [first,center,last,split_telescope,freeRow_empty hβ hs]
  rfl

theorem center_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site) (P : Finset Site) :
    0 ≤ center β o a P ∧ center β o a P ≤ G β (o-a) := by
  rw [center]
  split
  · refine ⟨charge_nonneg _ (freeRow_antitone hβ hs a) _ _,?_⟩
    rw [charge,Finset.coe_insert]
    exact insertion hβ hs _ _ _
  · exact ⟨le_rfl,G_nonneg hβ _⟩

theorem first_abs (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site) (P : Finset Site) :
    |first β o a P| ≤ 1 := by
  rw [first_eq hβ hs]
  exact deficit_abs hβ hs _ _

theorem center_abs (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site) (P : Finset Site) :
    |center β o a P| ≤ 1 := by
  have h := center_bounds hβ hs o a P
  rw [abs_of_nonneg h.1]
  exact h.2.trans (G_le_one hβ _)

theorem last_abs (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site) (P : Finset Site) :
    |last β o a P| ≤ 1 := by
  have hn : 0 ≤ last β o a P :=
    sum_nonneg fun z _ => charge_nonneg _ (freeRow_antitone hβ hs a) _ _
  rw [abs_of_nonneg hn]
  have hf : 0 ≤ first β o a P :=
    sum_nonneg fun z _ => charge_nonneg _ (freeRow_antitone hβ hs a) _ _
  linarith only [split hβ hs o a P,hf,(center_bounds hβ hs o a P).1,
    (deficit_bounds hβ hs a ↑P).2]

theorem ordered_total (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site) :
    mean (palmLaw β o) (first β o a) + mean (palmLaw β o) (center β o a) +
      mean (palmLaw β o) (last β o a) =
    2 * freeInteraction β a o ∅ - squareDeficit β a o := by
  let W := Cylinder.palmWeights hβ hs o
  have hf := first_abs hβ hs o a
  have hm := center_abs hβ hs o a
  have hl := last_abs hβ hs o a
  have h (P) : |first β o a P + center β o a P| ≤ 2 := by
    linarith only [abs_add (first β o a P) (center β o a P),hf P,hm P]
  rw [← matching hβ hs o a]
  change W.avg (first β o a) + W.avg (center β o a) + W.avg (last β o a) =
    W.avg (fun P => deficit β a ↑P)
  rw [← W.avg_add hf hm,← W.avg_add h hl]
  exact congrArg W.avg (funext (split hβ hs o a))

theorem mean_center_le (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site) :
    mean (palmLaw β o) (center β o a) ≤ G β (o-a) := by
  let W := Cylinder.palmWeights hβ hs o
  have h : ∀ _ : Finset Site, |G β (o-a)| ≤ |G β (o-a)| := fun _ => le_rfl
  exact (W.avg_le (center_abs hβ hs o a) h (fun P => (center_bounds hβ hs o a P).2)).trans_eq
    (W.avg_const _)

/-- Each lower estimate requires the opposite upper estimate.
There is no invariance assumption on either deleted graph. -/
theorem ordered_prices (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site)
    {p εA εC εI : ℝ}
    (ha : mean (palmLaw β o) (first β o a) ≤ p + εA)
    (hc : mean (palmLaw β o) (last β o a) ≤ p + εC)
    (hi : p - εI ≤ freeInteraction β a o ∅) :
    let s := second (ordinaryLaw β a) (ordinaryLaw β o)
    let A := mean (palmLaw β o) (first β o a)
    let C := mean (palmLaw β o) (last β o a)
    (p - (2 * εI + s + G β (o-a) + εC) ≤ A ∧ A ≤ p + εA) ∧
    (p - (2 * εI + s + G β (o-a) + εA) ≤ C ∧ C ≤ p + εC) :=
  two_sided (ordered_total hβ hs o a) ha (mean_center_le hβ hs o a) hc hi
    (squareDeficit_le hβ hs a o)

/-- Remove the specified part of the earlier sites. In the window
application this set is the ball of radius r₇₀ about the mark. -/
def retain (o : Site) (B : Set Site) : Rule := fun P => earlier o P \ B

theorem retain_inside (o : Site) (B : Set Site) : Inside (retain o B) :=
  fun P z hz => ((mem_earlier o z P).mp hz.1).1

def omission (β : ℝ) (o a : Site) (B : Set Site) (P : Finset Site) : ℝ :=
  freeRow β a (retain o B P) - freeRow β a (earlier o P)

theorem omission_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site)
    (B : Set Site) (P : Finset Site) :
    0 ≤ omission β o a B P ∧ omission β o a B P ≤ 1 :=
  ⟨sub_nonneg.mpr (freeRow_antitone hβ hs a (show retain o B P ⊆ earlier o P from fun _ h => h.1)),
    (sub_le_self _ (freeRow_bounds hβ hs a _).1).trans (freeRow_bounds hβ hs a _).2⟩

theorem omission_mean (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site) (B : Set Site) :
    mean (palmLaw β o) (fun P => deficit β a (retain o B P)) =
    mean (palmLaw β o) (first β o a) - mean (palmLaw β o) (omission β o a B) := by
  let W := Cylinder.palmWeights hβ hs o
  have hb (P) : |omission β o a B P| ≤ 1 := by
    have h := omission_bounds hβ hs o a B P
    rw [abs_of_nonneg h.1]
    exact h.2
  change W.avg (fun P => deficit β a (retain o B P)) = W.avg (first β o a) - W.avg (omission β o a B)
  rw [← W.avg_sub (first_abs hβ hs o a) hb]
  refine congrArg W.avg (funext fun P => ?_)
  rw [first_eq hβ hs,omission,deficit,deficit]
  ring

/-- The price on either side of the mark is a separate premise.
The omitted response has the actual depleted row in its definition. -/
theorem mean_half (hβ : 0 ≤ β) (hs : Summable (G β)) (o a : Site)
    (B : Set Site) {p ε : ℝ} (hε : 0 ≤ ε)
    (ha : mean (palmLaw β o) (first β o a) ≤ p + ε)
    (hc : mean (palmLaw β o) (last β o a) ≤ p + ε)
    (hi : p - ε ≤ freeInteraction β a o ∅)
    (he : mean (palmLaw β o) (omission β o a B) ≤ ε) :
    |mean (palmLaw β o) (fun P => deficit β a (retain o B P)) - p| ≤
      4 * ε + G β (o-a) + second (ordinaryLaw β a) (ordinaryLaw β o) := by
  have hm := (ordered_prices hβ hs o a ha hc hi).1
  have hd : 0 ≤ mean (palmLaw β o) (omission β o a B) :=
    tsum_nonneg fun P => mul_nonneg (palmLaw_nonneg hβ o P) (omission_bounds hβ hs o a B P).1
  have h2 : 0 ≤ second (ordinaryLaw β a) (ordinaryLaw β o) :=
    tsum_nonneg fun P => mul_nonneg (ordinaryLaw_nonneg hβ hs a P) (sq_nonneg _)
  rw [omission_mean hβ hs o a B,abs_le]
  constructor
  · linarith only [hm.1,he]
  · linarith only [hm.2,hd,G_nonneg hβ (o-a),hε,h2]

/-- Explicit lattice version of the inference to eq:threeprice. All
two-point estimates, both ordered upper estimates at each root, and
both cutoff comparisons are separate. If each ordinary square is at
most s, the square terms on the right sum to at most 12s. -/
theorem ordered_three (hβ : 0 ≤ β) (hs : Summable (G β)) (o a b : Site)
    (B : Set Site) {p ε : ℝ} (hε : 0 ≤ ε)
    (ha : mean (palmLaw β o) (first β o a) ≤ p + ε)
    (ha' : mean (palmLaw β o) (last β o a) ≤ p + ε)
    (hia : p - ε ≤ freeInteraction β a o ∅)
    (hea : mean (palmLaw β o) (omission β o a B) ≤ ε)
    (hb : mean (palmLaw β o) (first β o b) ≤ p + ε)
    (hb' : mean (palmLaw β o) (last β o b) ≤ p + ε)
    (hib : p - ε ≤ freeInteraction β b o ∅)
    (heb : mean (palmLaw β o) (omission β o b B) ≤ ε)
    (hi : |freeInteraction β a b ∅ - p| ≤ ε) :
    |mean (palmLaw β o) (fun P => freeApart β a b (retain o B P)) - (1 - 3*p)| ≤
      9 * ε + G β (o-a) + G β (o-b) +
      total (ordinaryLaw β a) (ordinaryLaw β b) (ordinaryLaw β o) +
      3 * second (ordinaryLaw β a) (ordinaryLaw β o) +
      3 * second (ordinaryLaw β b) (ordinaryLaw β o) := by
  have ht := three_price hβ hs o a b (retain_inside o B)
    (mean_half hβ hs o a B hε ha ha' hia hea)
    (mean_half hβ hs o b B hε hb hb' hib heb) hi
  have hn (v w : Site) : 0 ≤ second (ordinaryLaw β v) (ordinaryLaw β w) :=
    tsum_nonneg fun P => mul_nonneg (ordinaryLaw_nonneg hβ hs v P) (sq_nonneg _)
  have hz : 0 ≤ total (ordinaryLaw β a) (ordinaryLaw β b) (ordinaryLaw β o) :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hn a b) (hn a o))
      (hn b a)) (hn b o)) (hn o a)) (hn o b)
  rw [abs_le]
  constructor
  · linarith only [ht.1,hz,hn a o,hn b o]
  · linarith only [ht.2]

end
end IsingLattice.Charges
