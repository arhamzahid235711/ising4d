import Ising4D.formal.CJNChain

/-!
# Assigning two occurrences to each marked vertex

The set of labels and all connectivity choices are fixed before any
sites are assigned. Two distinct marker pairs may receive the same
site, and either may receive an endpoint site. The empty marker list
uses only the two terminal labels.
-/

namespace IsingCurrent.CJN.Links

open Finset
open scoped Classical
noncomputable section

variable {L V : Type*} [DecidableEq L]
variable {M : Family L} {i j : L} {a y : V} {ξ : Labelling L V} {Φ : Jet V}

theorem block_two (h : Jet.Sym Φ) (l : L → V)
    (hne : i ≠ j) (hd : Disjoint ({i,j} : Finset L) (legs M)) :
    block Φ l (legs (insert {i,j} M)) =
      block (Jet.D (l j) (Jet.D (l i) Φ)) l (legs M) := by
  have hi : i ∉ legs M := disjoint_left.mp hd (mem_insert_self _ _)
  have hj : j ∉ legs M := disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _))
  have he : ({i,j} : Finset L) ∪ legs M = insert i (insert j (legs M)) := by
    ext x; simp [or_assoc]
  rw [legs_insert,he,block_insert h l (by simp [hne,hi]),block_insert (h.deriv _) l hj]

theorem block_markers (h : Jet.Sym Φ) (l : L → V) (ω : Finset L → V)
    (u : List (Finset L)) (hu : u.Nodup) (hm : Matching u.toFinset)
    (hl : ∀ A ∈ u.toFinset, ∀ x ∈ A, l x = ω A) :
    block Φ l (legs u.toFinset) = Φ ((u.map ω).flatMap (fun z => [z,z])) := by
  induction u generalizing Φ with
  | nil => simp [block,legs]
  | cons A u ih =>
    rw [List.toFinset_cons] at hm hl ⊢
    obtain ⟨ha,hrest⟩ := List.nodup_cons.mp hu
    have ha' : A ∉ u.toFinset := by simpa only [List.mem_toFinset] using ha
    have hd : Disjoint A (legs u.toFinset) := by
      simpa only [erase_insert ha'] using hm.even.erase_disjoint (mem_insert_self _ _)
    have hh : Matching u.toFinset := by
      simpa only [erase_insert ha'] using hm.erase A
    obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp (hm.pairs _ (mem_insert_self _ _))
    have hi := hl _ (mem_insert_self _ _) i (mem_insert_self _ _)
    have hj := hl _ (mem_insert_self _ _) j (mem_insert_of_mem (mem_singleton_self _))
    rw [block_two h l hne hd,hi,hj,ih ((h.deriv _).deriv _) hrest hh
      (fun A hA => hl A (mem_insert_of_mem hA))]
    rfl

theorem block_value (h : Jet.Sym Φ) (hp : Places M i j a y ξ) (hm : Matching M)
    (hne : i ≠ j) (hd : Disjoint ({i,j} : Finset L) (legs M)) (ω : Finset L → V) :
    block Φ (ξ ω) (legs (insert {i,j} M)) =
      Φ (a :: y :: ((M.toList.map ω).flatMap (fun z => [z,z]))) := by
  rw [block_two h _ hne hd,hp.start,hp.finish]
  have ht := block_markers ((h.deriv a).deriv y) (ξ ω) ω M.toList (nodup_toList M)
    (by rwa [toList_toFinset]) (by rw [toList_toFinset]; exact hp.marks ω)
  rw [toList_toFinset] at ht
  exact ht

omit [DecidableEq L] in
theorem marks_inside (M : Family L) (ω : Finset L → V) (K : Set V) :
    (∏ A ∈ M, if ω A ∈ K then (1:ℝ) else 0) =
      if ∀ z ∈ M.toList.map ω, z ∈ K then (1:ℝ) else 0 := by
  have he : (∀ z ∈ M.toList.map ω, z ∈ K) ↔ ∀ A ∈ M, ω A ∈ K := by simp
  rw [prod_ite_zero,prod_const_one]
  exact if_congr he.symm rfl rfl

/-- Labels of one marker or the distinguished terminal pair. -/
abbrev Label (p : ℕ) := Option (Fin p) × Bool

def tag {p : ℕ} (t : Option (Fin p)) : Finset (Label p) := {(t,false),(t,true)}

def labels (p : ℕ) : Family (Label p) :=
  univ.image (fun t : Fin p => tag (some t))

def locate (p : ℕ) (a y : V) : Labelling (Label p) V := fun ω u =>
  match u.1 with
  | none => if u.2 then y else a
  | some i => ω (tag (some i))

theorem tag_disjoint {p : ℕ} {x y : Option (Fin p)} (h : x ≠ y) :
    Disjoint (tag x) (tag y) := by simp [tag,disjoint_left,h]

theorem labels_card (p : ℕ) : (labels p).card = p := by
  have hi : Function.Injective (fun t : Fin p => tag (some t)) := by
    intro x y he
    change tag (some x) = tag (some y) at he
    have hm : (some x,false) ∈ tag (some y) := he ▸ (show (some x,false) ∈ tag (some x)
      from mem_insert_self _ _)
    simpa [tag] using hm
  rw [labels,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem labels_match (p : ℕ) : Matching (labels p) := by
  have he (A) (ha : A ∈ labels p) : A.card = 2 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact card_eq_two.mpr ⟨_,_,by simp,rfl⟩
  refine ⟨⟨?_,fun A ha => ⟨card_pos.mp (by rw [he A ha]; decide),by rw [he A ha]; decide⟩⟩,he⟩
  intro A ha B hb hn
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  exact tag_disjoint (fun h => hn (congrArg tag h))

theorem labels_fresh (p : ℕ) :
    Disjoint (tag (p := p) none) (legs (labels p)) := by
  refine (disjoint_biUnion_right _ _ _).mpr fun A ha => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  exact tag_disjoint (by simp)

theorem locate_places (p : ℕ) (a y : V) :
    Places (labels p) (none,false) (none,true) a y (locate p a y) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro ω A ha u hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  simp only [tag,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl <;> rfl

end
end IsingCurrent.CJN.Links
