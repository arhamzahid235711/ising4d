import Ising4D.formal.CJNSubset

/-!
# A connected split without choosing an Euler tour

Internal blocks represent factors of a coefficient product. A second
partition groups labels into external pairs. For any internal block A,
remove the restriction that its labels have a common colour. The
exterior class of any i in A meets A evenly, since it is partitioned
by external pairs and all other internal blocks have even size.
Choose another j in that class. Every split keeping i and j on
opposite sides preserves connectivity.
-/

namespace IsingCurrent.CJN.Links

open Finset
open scoped Classical
noncomputable section

variable {L : Type*} [DecidableEq L]

abbrev Family (L : Type*) := Finset (Finset L)

def legs (F : Family L) : Finset L := F.biUnion id

structure EvenFamily (F : Family L) : Prop where
  disjoint : (↑F : Set (Finset L)).PairwiseDisjoint id
  blocks : ∀ A ∈ F, A.Nonempty ∧ Even A.card

def Uniform (A : Finset L) (p : L → Prop) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, p i ↔ p j

def Stable (F : Family L) (p : L → Prop) : Prop :=
  ∀ A ∈ F, Uniform A p

def Connected (E F : Family L) : Prop :=
  ∀ p : L → Prop, Stable E p → Stable F p → Uniform (legs E) p

def Tied (E F : Family L) (i j : L) : Prop :=
  ∀ p : L → Prop, Stable E p → Stable F p → (p i ↔ p j)

variable {E F H : Family L} {A B D : Finset L} {i j : L} {p : L → Prop}

theorem legs_insert (A : Finset L) (F : Family L) :
    legs (insert A F) = A ∪ legs F := by
  rw [legs,biUnion_insert]
  rfl

theorem legs_singleton (A : Finset L) : legs {A} = A := by simp [legs]

theorem subset_legs (h : A ∈ F) : A ⊆ legs F :=
  fun _ hx => mem_biUnion.mpr ⟨A,h,hx⟩

theorem not_mem_of_disjoint (ha : A.Nonempty) (h : Disjoint A (legs F)) : A ∉ F := by
  obtain ⟨i,hi⟩ := ha
  exact fun hf => disjoint_left.mp h hi (subset_legs hf hi)

omit [DecidableEq L] in
theorem EvenFamily.subset (hf : EvenFamily F) (h : H ⊆ F) : EvenFamily H :=
  ⟨fun _ ha _ hb he => hf.disjoint (h ha) (h hb) he,fun A ha => hf.blocks A (h ha)⟩

theorem EvenFamily.erase (hf : EvenFamily F) (A : Finset L) : EvenFamily (F.erase A) :=
  hf.subset (erase_subset _ _)

theorem EvenFamily.erase_disjoint (hf : EvenFamily F) (ha : A ∈ F) :
    Disjoint A (legs (F.erase A)) := by
  refine (disjoint_biUnion_right _ _ _).mpr fun B hb => ?_
  exact hf.disjoint ha (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm

theorem EvenFamily.insert (hf : EvenFamily F) (ha : A.Nonempty) (he : Even A.card)
    (hd : Disjoint A (legs F)) : EvenFamily (insert A F) := by
  constructor
  · rw [coe_insert,Set.pairwiseDisjoint_insert]
    exact ⟨hf.disjoint,fun B hb _ => (disjoint_biUnion_right _ _ _).mp hd B hb⟩
  · intro B hb
    rcases mem_insert.mp hb with rfl|hb
    · exact ⟨ha,he⟩
    · exact hf.blocks _ hb

omit [DecidableEq L] in
theorem even_empty : EvenFamily (∅ : Family L) := by
  constructor
  · simp
  · simp

theorem even_singleton (ha : A.Nonempty) (he : Even A.card) : EvenFamily {A} :=
  even_empty.insert ha he (by simp [legs])

omit [DecidableEq L] in
theorem Stable.subset (hp : Stable F p) (h : H ⊆ F) : Stable H p :=
  fun A ha => hp A (h ha)

theorem stable_insert : Stable (insert A F) p ↔ Uniform A p ∧ Stable F p := by
  simp only [Stable,forall_mem_insert]

omit [DecidableEq L] in
theorem uniform_filter (ha : Uniform A p) (he : Even A.card) :
    Even (A.filter p).card := by
  by_cases h : ∃ i ∈ A, p i
  · obtain ⟨i,hi,hip⟩ := h
    rw [filter_true_of_mem (fun j hj => (ha i hi j hj).mp hip)]
    exact he
  · push_neg at h
    rw [filter_false_of_mem h,card_empty]
    exact Even.zero

theorem EvenFamily.filtered (hf : EvenFamily F) (hp : Stable F p) :
    Even ((legs F).filter p).card := by
  induction F using Finset.induction_on with
  | empty => simp [legs]
  | @insert A F ha ih =>
    obtain ⟨hu,hs⟩ := stable_insert.mp hp
    have hd : Disjoint A (legs F) := by
      simpa only [erase_insert ha] using hf.erase_disjoint (mem_insert_self A F)
    rw [legs_insert,filter_union,card_union_of_disjoint
      (hd.mono (filter_subset _ _) (filter_subset _ _))]
    exact (uniform_filter hu (hf.blocks A (mem_insert_self A F)).2).add
      (ih (hf.subset (subset_insert _ _)) hs)

omit [DecidableEq L] in
theorem tied_stable (E F : Family L) (i : L) :
    Stable E (Tied E F i) ∧ Stable F (Tied E F i) := by
  constructor
  · intro A ha j hj k hk
    exact ⟨fun h p he hf => (h p he hf).trans (he A ha j hj k hk),
      fun h p he hf => (h p he hf).trans (he A ha k hk j hj)⟩
  · intro A ha j hj k hk
    exact ⟨fun h p he hf => (h p he hf).trans (hf A ha j hj k hk),
      fun h p he hf => (h p he hf).trans (hf A ha k hk j hj)⟩

/-- Enter an internal block again after leaving it along the exterior.
Only parity is used. The exterior may include a one-edge loop. -/
theorem exterior_mate (he : EvenFamily E) (hf : EvenFamily F) (hl : legs E = legs F)
    (ha : A ∈ F) (hi : i ∈ A) : ∃ j ∈ A, i ≠ j ∧ Tied E (F.erase A) i j := by
  let c := Tied E (F.erase A) i
  obtain ⟨hc,hc'⟩ := tied_stable E (F.erase A) i
  have h₀ := he.filtered hc
  have h₁ := (hf.erase A).filtered hc'
  have hl' : legs E = A ∪ legs (F.erase A) := by
    rw [hl,← legs_insert,insert_erase ha]
  rw [hl',filter_union,card_union_of_disjoint
    ((hf.erase_disjoint ha).mono (filter_subset _ _) (filter_subset _ _))] at h₀
  by_contra hn
  have hA : A.filter c = {i} := by
    ext j
    rw [mem_filter,mem_singleton]
    constructor
    · exact fun h => Classical.byContradiction fun h' => hn ⟨j,h.1,Ne.symm h',h.2⟩
    · rintro rfl
      exact ⟨hi,fun _ _ _ => Iff.rfl⟩
  change Even ((A.filter c).card + ((legs (F.erase A)).filter c).card) at h₀
  change Even ((legs (F.erase A)).filter c).card at h₁
  rw [hA,card_singleton,Nat.even_iff] at h₀
  rw [Nat.even_iff] at h₁
  omega

theorem Connected.split (hc : Connected E F) (ha : A ∈ F)
    (ht : Tied E (F.erase A) i j) (hi : i ∈ B) (hj : j ∈ D) (hu : B ∪ D = A) :
    Connected E (insert B (insert D (F.erase A))) := by
  intro p he hp
  obtain ⟨hb,hp⟩ := stable_insert.mp hp
  obtain ⟨hd,hp⟩ := stable_insert.mp hp
  have hij := ht p he hp
  have ha' (u) (h : u ∈ A) : p i ↔ p u := by
    rw [← hu] at h
    exact (mem_union.mp h).elim (fun h' => hb i hi u h')
      (fun h' => hij.trans (hd j hj u h'))
  apply hc p he
  rw [← insert_erase ha,stable_insert]
  exact ⟨fun u h v k => (ha' u h).symm.trans (ha' v k),hp⟩

theorem EvenFamily.card_le (hf : EvenFamily F) : F.card ≤ (legs F).card := by
  rw [legs,card_biUnion hf.disjoint]
  have h := sum_le_sum (s := F) (f := fun _ => (1:ℕ)) (g := fun A : Finset L => A.card)
    (fun A ha => card_pos.mpr (hf.blocks A ha).1)
  simpa only [sum_const,smul_eq_mul,mul_one] using h

theorem split_away (hf : EvenFamily F) (ha : A ∈ F)
    (hu : B ∪ D = A) (hd : Disjoint B D) :
    Disjoint B (legs (insert D (F.erase A))) ∧ Disjoint D (legs (F.erase A)) := by
  have h := hf.erase_disjoint ha
  rw [← hu,disjoint_union_left,hu] at h
  rw [legs_insert,disjoint_union_right]
  exact ⟨⟨hd,h.1⟩,h.2⟩

theorem split_legs (ha : A ∈ F) (hu : B ∪ D = A) :
    legs (insert B (insert D (F.erase A))) = legs F := by
  rw [legs_insert,legs_insert,← union_assoc,hu,← legs_insert,insert_erase ha]

theorem split_family (hf : EvenFamily F) (ha : A ∈ F)
    (hu : B ∪ D = A) (hd : Disjoint B D)
    (hb : B.Nonempty) (he : Even B.card) (hk : D.Nonempty) (he' : Even D.card) :
    EvenFamily (insert B (insert D (F.erase A))) := by
  obtain ⟨h₁,h₂⟩ := split_away hf ha hu hd
  exact ((hf.erase A).insert hk he' h₂).insert hb he h₁

theorem split_card (hf : EvenFamily F) (ha : A ∈ F) (hu : B ∪ D = A) (hd : Disjoint B D)
    (hb : B.Nonempty) (hk : D.Nonempty) :
    (insert B (insert D (F.erase A))).card = F.card + 1 := by
  obtain ⟨h₁,h₂⟩ := split_away hf ha hu hd
  rw [card_insert_of_not_mem (not_mem_of_disjoint hb h₁),card_insert_of_not_mem
    (not_mem_of_disjoint hk h₂),card_erase_add_one ha]

end
end IsingCurrent.CJN.Links
