import Ising4D.formal.CJNLinks

/-!
# Opening the last connected pairing at a distinguished link

Every internal and external block now has two distinct labels. Start
at i on the internal pairing. A direct step to j ends the circuit.
Otherwise the next external pair is a marker. Remove that marker
and the internal edge just traversed, moving i to the far side of
the marker. Recolouring the two omitted labels proves connectivity
of the remaining circuit.
-/

namespace IsingCurrent.CJN.Links

open Finset
open scoped Classical
noncomputable section

variable {L : Type*} [DecidableEq L]

structure Matching (F : Family L) : Prop where
  even : EvenFamily F
  pairs : ∀ A ∈ F, A.card = 2

structure Circuit (M F : Family L) (i j : L) : Prop where
  marks : Matching M
  factors : Matching F
  ne : i ≠ j
  fresh : Disjoint ({i,j} : Finset L) (legs M)
  same : legs (insert {i,j} M) = legs F
  connected : Connected (insert {i,j} M) F

variable {M F E : Family L} {A : Finset L} {i j k l : L}

theorem Matching.erase (h : Matching F) (A : Finset L) : Matching (F.erase A) :=
  ⟨h.even.erase A,fun B hb => h.pairs B (mem_erase.mp hb).2⟩

theorem Matching.endpoint (h : Matching F) (hi : i ∈ legs F) :
    ∃ k, i ≠ k ∧ ({i,k} : Finset L) ∈ F := by
  obtain ⟨A,ha,hi⟩ := mem_biUnion.mp hi
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (h.pairs A ha)
  change i ∈ ({x,y} : Finset L) at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact ⟨_,hxy,ha⟩
  · exact ⟨_,hxy.symm,by rw [Finset.pair_comm]; exact ha⟩

theorem EvenFamily.constant_member (h : EvenFamily F) (ha : A ∈ F) :
    Stable F (· ∈ A) := by
  intro B hb x hx y hy
  by_cases he : A = B
  · subst B; exact iff_of_true hx hy
  · have hd : Disjoint A B := h.disjoint ha hb he
    exact iff_of_false (fun h => disjoint_left.mp hd h hx) (fun h => disjoint_left.mp hd h hy)

theorem pair_even (h : i ≠ j) : Even ({i,j} : Finset L).card := by
  rw [card_eq_two.mpr ⟨i,j,h,rfl⟩]
  exact even_two

theorem Circuit.enlarged (c : Circuit M F i j) : EvenFamily (insert {i,j} M) :=
  c.marks.even.insert (insert_nonempty _ _) (pair_even c.ne) c.fresh

theorem Circuit.stop (c : Circuit M F i j) (h : ({i,j} : Finset L) ∈ F) :
    M = ∅ ∧ F = {{i,j}} := by
  have hu := c.connected (· ∈ ({i,j} : Finset L))
    (c.enlarged.constant_member (mem_insert_self _ _)) (c.factors.even.constant_member h)
  have hi : i ∈ legs (insert ({i,j} : Finset L) M) := subset_legs (mem_insert_self _ _) (mem_insert_self _ _)
  have hl (z) (hz : z ∈ legs (insert ({i,j} : Finset L) M)) : z ∈ ({i,j} : Finset L) :=
    (hu i hi z hz).mp (mem_insert_self _ _)
  constructor
  · ext A
    simp only [not_mem_empty,iff_false]
    intro ha
    obtain ⟨z,hz⟩ := (c.marks.even.blocks A ha).1
    have hm := subset_legs ha hz
    exact disjoint_left.mp c.fresh (hl z (by rw [legs_insert]; exact mem_union_right _ hm)) hm
  · ext A
    rw [mem_singleton]
    constructor
    · intro ha
      by_contra hn
      obtain ⟨z,hz⟩ := (c.factors.even.blocks A ha).1
      have hd : Disjoint A ({i,j} : Finset L) := c.factors.even.disjoint ha h hn
      exact disjoint_left.mp hd hz (hl z (by rw [c.same]; exact subset_legs ha hz))
    · rintro rfl
      exact h

theorem Circuit.side (c : Circuit M F i j) (h : ({k,l} : Finset L) ∈ M) :
    i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  have hi := disjoint_left.mp c.fresh (mem_insert_self _ _)
  have hj := disjoint_left.mp c.fresh (mem_insert_of_mem (mem_singleton_self _))
  have hk := subset_legs h (mem_insert_self _ _)
  have hl := subset_legs h (mem_insert_of_mem (mem_singleton_self _))
  exact ⟨fun e => hi (e.symm ▸ hk),fun e => hi (e.symm ▸ hl),
    fun e => hj (e.symm ▸ hk),fun e => hj (e.symm ▸ hl)⟩

theorem Circuit.deleted (c : Circuit M F i j) (h : ({k,l} : Finset L) ∈ M) :
    i ∉ legs (M.erase {k,l}) ∧ j ∉ legs (M.erase {k,l}) ∧
    k ∉ legs (M.erase {k,l}) ∧ l ∉ legs (M.erase {k,l}) := by
  have hm := c.marks.even.erase_disjoint h
  have hf := c.fresh
  have hr : legs M = ({k,l} : Finset L) ∪ legs (M.erase {k,l}) := by
    rw [← legs_insert,insert_erase h]
  rw [hr,disjoint_union_right] at hf
  exact ⟨disjoint_left.mp hf.2 (mem_insert_self _ _),
    disjoint_left.mp hf.2 (mem_insert_of_mem (mem_singleton_self _)),
    disjoint_left.mp hm (mem_insert_self _ _),
    disjoint_left.mp hm (mem_insert_of_mem (mem_singleton_self _))⟩

theorem Circuit.removed_disjoint (c : Circuit M F i j) (h : ({k,l} : Finset L) ∈ M)
    (hne : k ≠ l) :
    Disjoint ({i,k} : Finset L) (legs (insert {l,j} (M.erase {k,l}))) := by
  obtain ⟨_,hil,hjk,_⟩ := c.side h
  obtain ⟨hi,hj,hk,hl⟩ := c.deleted h
  rw [legs_insert]
  simp [disjoint_left,hil,c.ne,hi,hne,hjk.symm,hk]

theorem Circuit.removed_union (_c : Circuit M F i j) (h : ({k,l} : Finset L) ∈ M) :
    legs (insert {i,j} M) =
      ({i,k} : Finset L) ∪ legs (insert {l,j} (M.erase {k,l})) := by
  have hr : legs M = ({k,l} : Finset L) ∪ legs (M.erase {k,l}) := by
    rw [← legs_insert,insert_erase h]
  rw [legs_insert,legs_insert,hr]
  ext u
  simp only [mem_insert,mem_singleton,mem_union]
  tauto

theorem Circuit.removed_same (c : Circuit M F i j) (h : ({k,l} : Finset L) ∈ M)
    (hne : k ≠ l) (hf : ({i,k} : Finset L) ∈ F) :
    legs (insert {l,j} (M.erase {k,l})) = legs (F.erase {i,k}) := by
  have hr := c.removed_union h
  have hr' : legs F = ({i,k} : Finset L) ∪ legs (F.erase {i,k}) := by
    rw [← legs_insert,insert_erase hf]
  rw [c.same,hr'] at hr
  ext u
  by_cases hu : u ∈ ({i,k} : Finset L)
  · exact iff_of_false (disjoint_left.mp (c.removed_disjoint h hne) hu)
      (disjoint_left.mp (c.factors.even.erase_disjoint hf) hu)
  · have hw := Finset.ext_iff.mp hr u
    simpa only [mem_union,hu,false_or] using hw.symm

theorem Stable.replace {p q : L → Prop} (h : Stable F p)
    (he : ∀ z ∈ legs F, q z ↔ p z) : Stable F q := by
  intro A ha x hx y hy
  exact (he x (subset_legs ha hx)).trans
    ((h A ha x hx y hy).trans (he y (subset_legs ha hy)).symm)

theorem uniform_pair {p : L → Prop} : Uniform {i,j} p ↔ (p i ↔ p j) := by
  refine ⟨fun h => h _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_singleton_self _)),?_⟩
  intro h x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> tauto

theorem Circuit.removed_connected (c : Circuit M F i j) (h : ({k,l} : Finset L) ∈ M)
    (hne : k ≠ l) (hf : ({i,k} : Finset L) ∈ F) :
    Connected (insert {l,j} (M.erase {k,l})) (F.erase {i,k}) := by
  intro p he hp
  let q := fun u => if u ∈ ({i,k} : Finset L) then p j else p u
  have hr (u) (hu : u ∈ legs (insert {l,j} (M.erase {k,l}))) : q u ↔ p u := by
    have hs := disjoint_left.mp (c.removed_disjoint h hne).symm hu
    simp only [q,if_neg hs]
  have hu (u) (hw : u ∈ legs (insert {l,j} (M.erase {k,l}))) :
      u ∈ legs (insert {i,j} M) := by
    rw [c.removed_union h]
    exact mem_union_right _ hw
  obtain ⟨hlj,hm⟩ := stable_insert.mp he
  have hl := hr l (subset_legs (mem_insert_self _ _) (mem_insert_self _ _))
  have hj := hr j (subset_legs (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))
  have hqi : q i ↔ p j := by simp [q]
  have hqk : q k ↔ p j := by simp [q]
  have eq : Stable (insert {i,j} M) q := by
    rw [stable_insert,uniform_pair]
    refine ⟨hqi.trans hj.symm,?_⟩
    rw [← insert_erase h,stable_insert,uniform_pair]
    refine ⟨hqk.trans ((uniform_pair.mp hlj).symm.trans hl.symm),hm.replace ?_⟩
    intro u hv
    exact hr u (by rw [legs_insert]; exact mem_union_right _ hv)
  have fq : Stable F q := by
    rw [← insert_erase hf,stable_insert,uniform_pair]
    refine ⟨hqi.trans hqk.symm,hp.replace ?_⟩
    rw [← c.removed_same h hne hf]
    exact hr
  have ht := c.connected q eq fq
  exact fun u hv v hw => (hr u hv).symm.trans
    ((ht u (hu u hv) v (hu v hw)).trans (hr v hw))

theorem Circuit.remove (c : Circuit M F i j) (h : ({k,l} : Finset L) ∈ M)
    (hne : k ≠ l) (hf : ({i,k} : Finset L) ∈ F) :
    Circuit (M.erase {k,l}) (F.erase {i,k}) l j := by
  obtain ⟨_,_,_,hjl⟩ := c.side h
  obtain ⟨_,hj,_,hl⟩ := c.deleted h
  exact ⟨c.marks.erase _,c.factors.erase _,hjl.symm,by simp [disjoint_left,hl,hj],
    c.removed_same h hne hf,c.removed_connected h hne hf⟩

/-- Either the circuit is the two terminal labels or it has a first
marker, selected independently of all site assignments. -/
theorem Circuit.first (c : Circuit M F i j) :
    (M = ∅ ∧ F = {{i,j}}) ∨
    ∃ k l, i ≠ k ∧ k ≠ l ∧ ({i,k} : Finset L) ∈ F ∧ ({k,l} : Finset L) ∈ M ∧
      Circuit (M.erase {k,l}) (F.erase {i,k}) l j := by
  have hi : i ∈ legs F := by
    rw [← c.same,legs_insert]
    simp
  obtain ⟨k,hik,hf⟩ := c.factors.endpoint hi
  by_cases h : k = j
  · subst k
    exact Or.inl (c.stop hf)
  have hk := subset_legs hf (mem_insert_of_mem (mem_singleton_self k))
  rw [← c.same,legs_insert] at hk
  have hkm := (mem_union.mp hk).resolve_left (by simp [hik.symm,h])
  obtain ⟨l,hkl,hm⟩ := c.marks.endpoint hkm
  exact Or.inr ⟨k,l,hik,hkl,hf,hm,c.remove hm hkl hf⟩

end
end IsingCurrent.CJN.Links
