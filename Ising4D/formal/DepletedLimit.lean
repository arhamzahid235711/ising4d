import Ising4D.formal.ArmLimit
import Ising4D.formal.SimonLieb
import Ising4D.formal.AGLimit

/-!
# Free limits after deleting vertices

Compare the weighted interaction and the weighted rows over finite
induced volumes on the four-dimensional lattice. Zero extension and
an explicit surviving-terminal test agree with deleting the vertices
in the larger finite volume. The full susceptibility denominator is
kept fixed. The supremum over volumes thus gives the actual free
limit, including at deleted designated sites.
-/

namespace IsingLattice.Depleted

open Filter Finset IsingCurrent CurrentSwitch IsingCurrent.Ordered
  IsingCurrent.ConnectedHit IsingCurrent.Simultaneous Simon
open scoped Classical Topology
noncomputable section

variable {S D : Finset Site} {β : ℝ}

/-- Disconnection is a polynomial in the surviving spin labels, even
when the source bits of two of those labels cancel. -/
theorem disconnection_in (h : D ⊆ S) (hβ : 0 ≤ β) (a x b y : S) :
    afterDeletion (spinGraph S) (fun _ => β) disconnection (Simon.exterior S D) a x b y =
      AG.restrictedJ β a b D (x,y) := by
  by_cases hh : a.val ∈ D ∧ x.val ∈ D ∧ b.val ∈ D ∧ y.val ∈ D
  · have hz : ¬((a ∈ Simon.exterior S D ∨ x ∈ Simon.exterior S D) ∨ (b ∈ Simon.exterior S D ∨ y ∈ Simon.exterior S D)) := by
      simp [Simon.exterior,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
    let A : D := ⟨a,hh.1⟩
    let X : D := ⟨x,hh.2.1⟩
    let B : D := ⟨b,hh.2.2.1⟩
    let Y : D := ⟨y,hh.2.2.2⟩
    let s := spinSub h
    rw [afterDeletion,if_neg hz,AG.restrictedJ,if_pos hh,finiteJ_eq D hβ A X B Y]
    have hp := s.pairW_pad (fun _ => β) (fun _ => β) (pair A X) (pair B Y)
      (onTotal (fun N => ¬Joined (spinGraph S) N a b) (fun _ _ => 1))
    rw [pad_pair,pad_pair,erase_eq_pad] at hp
    refine hp.trans ?_
    refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    have hj : Joined (spinGraph S) (pad s.edges (n+m)) a b ↔ Joined (spinGraph D) (n+m) A B := by
      change s.vertices B ∈ cluster (spinGraph S) (pad s.edges (n+m)) (s.vertices A) ↔ B ∈ cluster (spinGraph D) (n+m) A
      rw [s.cluster_pad,s.vertices.injective.mem_set_image]
    simp only [onTotal,← pad_add,hj]
  · have hz : (a ∈ Simon.exterior S D ∨ x ∈ Simon.exterior S D) ∨ (b ∈ Simon.exterior S D ∨ y ∈ Simon.exterior S D) := by
      apply Classical.byContradiction
      intro hn
      apply hh
      simp only [Simon.exterior,Set.mem_setOf_eq,not_or,not_not] at hn
      exact ⟨hn.1.1,hn.1.2,hn.2.1,hn.2.2⟩
    rw [afterDeletion,if_pos hz,AG.restrictedJ,if_neg hh]

theorem row_in (h : D ⊆ S) (β : ℝ) (a : S) :
    palmRow D β a.val =
      amount (spinGraph S) (fun _ => β) (palmWeight S β) a (Simon.exterior S D) := by
  have hsup : Function.support (spinPair D β a.val) ⊆ Set.range (embedSites S) := by
    intro x hx
    by_cases hh : x ∈ D
    · exact ⟨⟨x,h hh⟩,rfl⟩
    · exact (hx (by simp [spinPair,hh])).elim
  rw [palmRow, ← (embedSites S).injective.tsum_eq hsup,tsum_fintype,amount,row]
  simp_rw [palmWeight, ← mul_sum,one_div,inv_mul_eq_div]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hh : a.val ∈ D ∧ x.val ∈ D
  · rw [remaining_eq h β a x hh.1 hh.2]
    exact spinPair_eq β hh.1 hh.2
  · have hh' : a ∈ Simon.exterior S D ∨ x ∈ Simon.exterior S D := by
      simp only [Simon.exterior,Set.mem_setOf_eq]
      exact not_and_or.mp hh
    rw [remaining,if_pos hh']
    exact dif_neg hh

def finiteApart (S : Finset Site) (β : ℝ) (a b : Site) : ℝ :=
  (1 / chi β) * (1 / chi β) * AG.mass β S a b

def finiteInteraction (S : Finset Site) (β : ℝ) (a b : Site) : ℝ :=
  palmRow S β a * palmRow S β b - finiteApart S β a b

theorem apart_in (h : D ⊆ S) (hβ : 0 ≤ β) (a b : S) :
    finiteApart D β a b =
      pairSum (afterDeletion (spinGraph S) (fun _ => β) disconnection (Simon.exterior S D))
        (palmWeight S β) (palmWeight S β) a b := by
  have hz (p : Site × Site) (hp : p ∉ S ×ˢ S) : AG.restrictedJ β a b D p = 0 :=
    if_neg fun ht => hp (mem_product.mpr ⟨h ht.2.1,h ht.2.2.2⟩)
  rw [finiteApart,AG.mass,tsum_eq_sum hz,sum_product,← sum_coe_sort,mul_sum,pairSum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort,mul_sum]
  exact sum_congr rfl fun y _ => by rw [disconnection_in h hβ]; rfl

theorem interaction_in (h : D ⊆ S) (hβ : 0 ≤ β) (a b : S) :
    finiteInteraction D β a b =
      encounters (spinGraph S) (fun _ => β) (palmWeight S β) (palmWeight S β)
        a b (Simon.exterior S D) := by
  rw [finiteInteraction,apart_in h hβ,row_in h β a,row_in h β b]
  exact sub_eq_of_eq_add (deleted_split _ _ _ _ _ _ _).symm

theorem exterior_self (S : Finset Site) : Simon.exterior S S = ∅ := by
  ext x
  simp [Simon.exterior,x.property]

theorem full_in (S : Finset Site) (hβ : 0 ≤ β) (a b : S) :
    finiteInteraction S β a b =
      encounters (spinGraph S) (fun _ => β) (palmWeight S β) (palmWeight S β) a b ∅ := by
  rw [interaction_in (Subset.refl S) hβ,exterior_self]

theorem weight_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) (a : S) :
    0 ≤ palmWeight S β a := div_nonneg zero_le_one (zero_le_one.trans (chi_ge_one hβ hs))

theorem row_nonneg (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    0 ≤ palmRow S β a := by
  rw [← finiteArm_mass S hβ]
  exact tsum_nonneg (finiteArm_nonneg _ hβ hs a)

theorem row_le (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    palmRow S β a ≤ 1 := by
  by_cases ha : a ∈ S
  · rw [palmRow_eq S β ⟨a,ha⟩]
    exact palm_row_le S hβ hs _
  · simp [palmRow,spinPair,ha]

theorem finiteApart_nonneg (S : Finset Site) (hβ : 0 ≤ β) (a b : Site) :
    0 ≤ finiteApart S β a b := mul_nonneg (mul_self_nonneg _) (AG.mass_nonneg hβ S a b)

theorem interaction_nonneg (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) :
    0 ≤ finiteInteraction S β a b := by
  let T := S ∪ {a,b}
  let A : T := ⟨a,by simp [T]⟩
  let B : T := ⟨b,by simp [T]⟩
  rw [interaction_in (show S ⊆ T from subset_union_left) hβ A B]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg
    (mul_nonneg (weight_nonneg hβ hs T x) (weight_nonneg hβ hs T y))
    (Interaction.after_nonneg _ _ _ _ _ _ _ (fun _ => hβ))

theorem interaction_le (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) :
    finiteInteraction S β a b ≤ 1 := by
  refine (sub_le_self _ (finiteApart_nonneg S hβ a b)).trans ?_
  exact mul_le_one₀ (row_le _ hβ hs _) (row_nonneg _ hβ hs _) (row_le _ hβ hs _)

theorem row_mono (h : D ⊆ S) (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    palmRow D β a ≤ palmRow S β a := by
  let T := insert a S
  let A : T := ⟨a,mem_insert_self _ _⟩
  have ht : S ⊆ T := subset_insert _ _
  rw [row_in (h.trans ht) β A,row_in ht β A]
  exact row_antitone _ _ _ _ (fun _ => hβ) (weight_nonneg hβ hs T)
    (fun _ hx hD => hx (h hD))

theorem interaction_mono (h : D ⊆ S) (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) :
    finiteInteraction D β a b ≤ finiteInteraction S β a b := by
  let T := S ∪ {a,b}
  let A : T := ⟨a,by simp [T]⟩
  let B : T := ⟨b,by simp [T]⟩
  have ht : S ⊆ T := subset_union_left
  rw [interaction_in (h.trans ht) hβ A B,interaction_in ht hβ A B]
  exact Interaction.weighted_antitone _ _ _ _ _ _ (fun _ => hβ) (weight_nonneg hβ hs T)
    (weight_nonneg hβ hs T) (fun _ hx hD => hx (h hD))

/-- Delete all vertices of F before computing a free volume. -/
def survive (S : Finset Site) (F : Set Site) : Finset Site := S.filter (· ∉ F)

theorem survive_subset (S : Finset Site) (F : Set Site) : survive S F ⊆ S := filter_subset _ _

theorem survive_mono (h : D ⊆ S) (F : Set Site) : survive D F ⊆ survive S F := filter_subset_filter _ h

theorem survive_antitone (S : Finset Site) {F H : Set Site} (h : F ⊆ H) :
    survive S H ⊆ survive S F := by
  intro x hx
  obtain ⟨hs,hh⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hs,fun hf => hh (h hf)⟩

theorem survive_empty (S : Finset Site) : survive S ∅ = S := by simp [survive]

def pullback (S : Finset Site) (F : Set Site) : Set S := {x : S | x.val ∈ F}

theorem exterior_survive (S : Finset Site) (F : Set Site) :
    Simon.exterior S (survive S F) = pullback S F := by
  ext x
  simp [Simon.exterior,survive,pullback,x.property]

theorem pullback_lift (S : Finset Site) (P : Set S) :
    pullback S ↑(liftCluster S P) = P := by
  ext x
  exact mem_liftCluster S P x

def freeRow (β : ℝ) (a : Site) (F : Set Site) : ℝ :=
  ⨆ S : Finset Site, palmRow (survive S F) β a

def freeInteraction (β : ℝ) (a b : Site) (F : Set Site) : ℝ :=
  ⨆ S : Finset Site, finiteInteraction (survive S F) β a b

def freeApart (β : ℝ) (a b : Site) (F : Set Site) : ℝ :=
  freeRow β a F * freeRow β b F - freeInteraction β a b F

theorem row_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (F : Set Site) :
    Tendsto (fun S => palmRow (survive S F) β a) atTop (𝓝 (freeRow β a F)) := by
  apply tendsto_atTop_ciSup
  · exact fun _ _ h => row_mono (survive_mono h F) hβ hs a
  · exact ⟨1,by rintro _ ⟨S,rfl⟩; exact row_le _ hβ hs _⟩

theorem interaction_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) (F : Set Site) :
    Tendsto (fun S => finiteInteraction (survive S F) β a b) atTop
      (𝓝 (freeInteraction β a b F)) := by
  apply tendsto_atTop_ciSup
  · exact fun _ _ h => interaction_mono (survive_mono h F) hβ hs a b
  · exact ⟨1,by rintro _ ⟨S,rfl⟩; exact interaction_le _ hβ hs _ _⟩

/-- No order property of disconnection is assumed in taking this limit. -/
theorem apart_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) (F : Set Site) :
    Tendsto (fun S => finiteApart (survive S F) β a b) atTop (𝓝 (freeApart β a b F)) := by
  have ht := ((row_tendsto hβ hs a F).mul (row_tendsto hβ hs b F)).sub
    (interaction_tendsto hβ hs a b F)
  exact ht.congr fun S => by rw [finiteInteraction,sub_sub_cancel]

theorem freeRow_empty (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    freeRow β a ∅ = 1 := by
  have ht := row_tendsto hβ hs a ∅
  simp only [survive_empty] at ht
  exact tendsto_nhds_unique ht (palmRow_tendsto hβ hs a)

theorem freeApart_empty (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) :
    freeApart β a b ∅ = (1 / chi β) * (1 / chi β) * ∑' p : Site × Site, J β a p.1 b p.2 := by
  have ht := apart_tendsto hβ hs a b ∅
  simp only [survive_empty,finiteApart] at ht
  rw [AG.translate_mass hβ a b]
  exact tendsto_nhds_unique ht ((AG.mass_tendsto hβ hs a b).const_mul _)

theorem freeRow_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (F : Set Site) :
    0 ≤ freeRow β a F ∧ freeRow β a F ≤ 1 :=
  ⟨ge_of_tendsto' (row_tendsto hβ hs a F) fun _ => row_nonneg _ hβ hs _,
   le_of_tendsto' (row_tendsto hβ hs a F) fun _ => row_le _ hβ hs _⟩

theorem freeInteraction_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) (F : Set Site) :
    0 ≤ freeInteraction β a b F ∧ freeInteraction β a b F ≤ 1 :=
  ⟨ge_of_tendsto' (interaction_tendsto hβ hs a b F) fun _ => interaction_nonneg _ hβ hs _ _,
   le_of_tendsto' (interaction_tendsto hβ hs a b F) fun _ => interaction_le _ hβ hs _ _⟩

theorem freeApart_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) (F : Set Site) :
    0 ≤ freeApart β a b F ∧ freeApart β a b F ≤ 1 := by
  refine ⟨ge_of_tendsto' (apart_tendsto hβ hs a b F) fun _ => finiteApart_nonneg _ hβ _ _,?_⟩
  refine (sub_le_self _ (freeInteraction_bounds hβ hs a b F).1).trans ?_
  have ha := freeRow_bounds hβ hs a F
  have hb := freeRow_bounds hβ hs b F
  exact mul_le_one₀ ha.2 hb.1 hb.2

theorem freeRow_antitone (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    Antitone (freeRow β a) := fun _ _ h =>
  le_of_tendsto_of_tendsto' (row_tendsto hβ hs _ _) (row_tendsto hβ hs _ _)
    fun S => row_mono (survive_antitone S h) hβ hs _

theorem freeInteraction_antitone (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) :
    Antitone (freeInteraction β a b) := fun _ _ h =>
  le_of_tendsto_of_tendsto' (interaction_tendsto hβ hs _ _ _) (interaction_tendsto hβ hs _ _ _)
    fun S => interaction_mono (survive_antitone S h) hβ hs _ _

end
end IsingLattice.Depleted
