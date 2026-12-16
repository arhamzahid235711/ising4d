import Ising4D.formal.LatticeOrder

/-!
# The inner cutoff in an ordered response

Delete the earlier sites outside the cutoff first, then those inside.
When adding an interior site, all the preceding holes in its local
window agree with the original order. The very same local charge bound
thus controls each ordered half and the omitted response. No assertion
about monotonicity of hitting probabilities enters this argument.
-/

namespace IsingLattice.Charges

open Finset IsingCurrent.Ordered Depleted Loss
open scoped Classical
noncomputable section

variable {β : ℝ}

attribute [local instance 2000] siteOrder
local instance (priority := 3000) : LT Site := siteOrder.toLT
local instance (priority := 3000) : DecidableLT Site := siteOrder.toDecidableLT

/-- The sites inside the cutoff that preceded o. -/
def removed (o : Site) (B : Set Site) (P : Finset Site) : Finset Site :=
  (prior P o).filter (· ∈ B)

/-- Previously deleted set when the exterior block was removed first. -/
def before (o : Site) (B : Set Site) (P : Finset Site) (z : Site) : Set Site :=
  retain o B P ∪ earlier z (removed o B P)

def addCost (β : ℝ) (a : Site) (F : Set Site) (z : Site) : ℝ :=
  freeRow β a F - freeRow β a (insert z F)

theorem mem_removed (o z : Site) (B : Set Site) (P : Finset Site) :
    z ∈ removed o B P ↔ (z ∈ P ∧ z < o) ∧ z ∈ B := by
  simp only [removed,prior,mem_filter]

theorem join_removed (o : Site) (B : Set Site) (P : Finset Site) :
    retain o B P ∪ ↑(removed o B P) = earlier o P := by
  ext z
  simp only [retain,earlier,Set.mem_union,Set.mem_diff,mem_coe,removed,mem_filter]
  tauto

theorem fresh_before {o z : Site} {B : Set Site} {P : Finset Site}
    (hz : z ∈ removed o B P) : z ∉ before o B P z := by
  rintro (h|h)
  · exact h.2 (mem_filter.mp hz).2
  · exact (@lt_irrefl Site siteOrder.toPreorder z) (mem_filter.mp h).2

theorem local_before {o z : Site} {B Q : Set Site} {P : Finset Site}
    (hz : z ∈ removed o B P) (hq : Q ⊆ B) :
    before o B P z ∩ Q = earlier z P ∩ Q := by
  have hzo := ((mem_removed _ _ _ _).mp hz).1.2
  ext y
  simp only [before,retain,earlier,Set.mem_inter_iff,Set.mem_union,Set.mem_diff,mem_coe,
    prior,mem_filter,mem_removed]
  constructor
  · rintro ⟨h|h,hy⟩
    · exact (h.2 (hq hy)).elim
    · exact ⟨⟨h.1.1.1,h.2⟩,hy⟩
  · rintro ⟨⟨hp,hl⟩,hy⟩
    exact ⟨Or.inr ⟨⟨⟨hp,@lt_trans Site siteOrder.toPreorder y z o hl hzo⟩,hq hy⟩,hl⟩,hy⟩

theorem omission_eq_sum (β : ℝ) (o a : Site) (B : Set Site) (P : Finset Site) :
    omission β o a B P =
      ∑ z ∈ removed o B P, addCost β a (before o B P z) z := by
  let R := fun F => freeRow β a (retain o B P ∪ F)
  have he := telescope R (removed o B P)
  unfold R at he
  rw [Set.union_empty,join_removed] at he
  rw [omission,← he]
  refine sum_congr rfl fun z _ => ?_
  simp only [charge,addCost,before,earlier,coe_insert,Set.union_insert]

theorem addCost_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (a z : Site) (F : Set Site) :
    0 ≤ addCost β a F z ∧ addCost β a F z ≤ G β (z-a) :=
  ⟨sub_nonneg.mpr (freeRow_antitone hβ hs a (Set.subset_insert z F)),insertion hβ hs a z F⟩

abbrev Price := Finset Site → Site → ℝ

/-- A single pointwise inequality in every graph agreeing in the given
window. For sites near the boundary one may take the empty window and
the constant 1 by addCost_bounds. -/
structure Envelope (β : ℝ) (a : Site) (Q : Site → Set Site) (u : Price) : Prop where
  bounds : ∀ P z, 0 ≤ u P z ∧ u P z ≤ 1
  upper : ∀ P z, z ∈ P → ∀ F : Set Site, z ∉ F →
    F ∩ Q z = earlier z P ∩ Q z → addCost β a F z ≤ G β (z-a) * u P z

def onSet (A : Set Site) (P : Finset Site) : Finset Site := P.filter (· ∈ A)

/-- The actual marked weight always includes the full spin kernel. -/
def score (β : ℝ) (a : Site) (u : Price) (A : Set Site) (P : Finset Site) : ℝ :=
  ∑ z ∈ onSet A P, G β (z-a) * u P z

def meanScore (β : ℝ) (o a : Site) (u : Price) (A : Set Site) : ℝ :=
  mean (palmLaw β o) (score β a u A)

theorem score_abs (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site)
    {u : Price} (hu : ∀ P z, 0 ≤ u P z ∧ u P z ≤ 1) (A : Set Site) (P : Finset Site) :
    |score β a u A P| ≤ chi β := by
  have hn : 0 ≤ score β a u A P :=
    sum_nonneg fun z _ => mul_nonneg (G_nonneg hβ _) (hu P z).1
  rw [abs_of_nonneg hn,← G_row_tsum β a]
  exact (sum_le_sum fun z _ => mul_le_of_le_one_right (G_nonneg hβ _) (hu P z).2).trans
    ((G_row_summable hs a).sum_le_tsum _ (fun _ _ => G_nonneg hβ _))

variable {o a b : Site} {Q : Site → Set Site} {u : Price}

theorem Envelope.charge_le (hu : Envelope β a Q u) {P : Finset Site} {z : Site}
    (hz : z ∈ P) : charge (freeRow β a) P z ≤ G β (z-a) * u P z := by
  rw [charge,coe_insert]
  exact hu.upper P z hz _ (fun h => (@lt_irrefl Site siteOrder.toPreorder z) (mem_filter.mp h).2) rfl

theorem Envelope.first_le (hu : Envelope β a Q u) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (o : Site) :
    mean (palmLaw β o) (first β o a) ≤ meanScore β o a u {z | z < o} := by
  refine (Cylinder.palmWeights hβ hs o).avg_le (first_abs hβ hs o a)
    (score_abs hβ hs a hu.bounds _) (fun P => ?_)
  have he : onSet {z | z < o} P = P.filter (fun z => z < o) := by
    ext z
    simp only [onSet,mem_filter,Set.mem_setOf_eq]
  rw [first,score,he]
  refine sum_le_sum fun z hz => ?_
  exact hu.charge_le (mem_filter.mp hz).1

theorem Envelope.last_le (hu : Envelope β a Q u) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (o : Site) :
    mean (palmLaw β o) (last β o a) ≤ meanScore β o a u {z | o < z} := by
  refine (Cylinder.palmWeights hβ hs o).avg_le (last_abs hβ hs o a)
    (score_abs hβ hs a hu.bounds _) (fun P => ?_)
  have he : onSet {z | o < z} P = P.filter (fun z => o < z) := by
    ext z
    simp only [onSet,mem_filter,Set.mem_setOf_eq]
  rw [last,score,he]
  refine sum_le_sum fun z hz => ?_
  exact hu.charge_le (mem_filter.mp hz).1

theorem Envelope.omission_le (hu : Envelope β a Q u) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (o : Site) {B : Set Site} (hq : ∀ z ∈ B, Q z ⊆ B) :
    mean (palmLaw β o) (omission β o a B) ≤ meanScore β o a u {z | z < o ∧ z ∈ B} := by
  have hb (P) : |omission β o a B P| ≤ 1 := by
    have h := omission_bounds hβ hs o a B P
    rw [abs_of_nonneg h.1]
    exact h.2
  refine (Cylinder.palmWeights hβ hs o).avg_le hb
    (score_abs hβ hs a hu.bounds _) (fun P => ?_)
  have he : onSet {z | z < o ∧ z ∈ B} P = removed o B P := by
    ext z
    simp only [onSet,mem_filter,Set.mem_setOf_eq,mem_removed,and_assoc]
  rw [omission_eq_sum,score,he]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨⟨hp,_⟩,hzB⟩ := (mem_removed _ _ _ _).mp hz
  exact hu.upper P z hp _ (fresh_before hz) (local_before hz (hq z hzB))

/-- The three deterministic ranges to be estimated for one root. -/
structure Ranges (β : ℝ) (o a : Site) (B : Set Site) (p ε : ℝ)
    (Q : Site → Set Site) (u : Price) : Prop where
  envelope : Envelope β a Q u
  inside : ∀ z ∈ B, Q z ⊆ B
  lower : p - ε ≤ freeInteraction β a o ∅
  left : meanScore β o a u {z | z < o} ≤ p + ε
  right : meanScore β o a u {z | o < z} ≤ p + ε
  inner : meanScore β o a u {z | z < o ∧ z ∈ B} ≤ ε

/-- The coefficient of p follows from estimates on the same pointwise
charge bound for three different ranges at each root. -/
theorem ranges_three (hβ : 0 ≤ β) (hs : Summable (G β)) {B : Set Site}
    {p ε s : ℝ} (hε : 0 ≤ ε) {Q' : Site → Set Site} {u' : Price}
    (ha : Ranges β o a B p ε Q u) (hb : Ranges β o b B p ε Q' u')
    (hi : |freeInteraction β a b ∅ - p| ≤ ε)
    (hab : second (ordinaryLaw β a) (ordinaryLaw β b) ≤ s)
    (hao : second (ordinaryLaw β a) (ordinaryLaw β o) ≤ s)
    (hba : second (ordinaryLaw β b) (ordinaryLaw β a) ≤ s)
    (hbo : second (ordinaryLaw β b) (ordinaryLaw β o) ≤ s)
    (hoa : second (ordinaryLaw β o) (ordinaryLaw β a) ≤ s)
    (hob : second (ordinaryLaw β o) (ordinaryLaw β b) ≤ s) :
    |mean (palmLaw β o) (fun P => freeApart β a b (retain o B P)) - (1 - 3*p)| ≤
      9 * ε + G β (o-a) + G β (o-b) + 12*s := by
  refine (ordered_three hβ hs o a b B hε
    ((ha.envelope.first_le hβ hs o).trans ha.left)
    ((ha.envelope.last_le hβ hs o).trans ha.right) ha.lower
    ((ha.envelope.omission_le hβ hs o ha.inside).trans ha.inner)
    ((hb.envelope.first_le hβ hs o).trans hb.left)
    ((hb.envelope.last_le hβ hs o).trans hb.right) hb.lower
    ((hb.envelope.omission_le hβ hs o hb.inside).trans hb.inner) hi).trans ?_
  unfold total
  linarith only [hab,hao,hba,hbo,hoa,hob]

end
end IsingLattice.Charges
