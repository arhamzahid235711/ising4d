import Ising4D.formal.MinimalWall

/-!
# Counting the minimal contours by disjoint certificates

Declare the contour edges open. Close every other bond starting
within one lattice spacing of a contour bond, and every other bond
in a short initial segment of the positive axis. The segment length
is the size of the contour. Its purpose is to force two compatible
contours to share an edge. Connectivity then forces equality.

At most 325 bits are specified per edge. The bound is deliberately
loose. It is independent of the size of the volume.
-/

namespace IsingLattice.Contour
noncomputable section
open Finset
open scoped Classical

variable {R : ℕ} {C D E P : Finset Edge}

def candidates (E : Finset Edge) := E.powerset.filter Minimal

theorem mem_candidates : C ∈ candidates E ↔ C ⊆ E ∧ Minimal C := by
  simp [candidates]

def aroundSet (U : Finset Site) (e : Edge) : Finset Edge :=
  (U ×ˢ (univ : Finset (Fin 4))).image (fun q => bond (e.1+q.1) q.2)

theorem mem_aroundSet {U : Finset Site} {e f : Edge} (hf : Forward f.1 f.2) (hn : f.1 - e.1 ∈ U) :
    f ∈ aroundSet U e := by
  obtain ⟨i,hi⟩ := hf
  refine mem_image.mpr ⟨(f.1-e.1,i),mem_product.mpr ⟨hn,mem_univ _⟩,?_⟩
  change bond (e.1 + (f.1-e.1)) i = f
  rw [add_sub_cancel]
  exact Prod.ext rfl hi.symm

def around := aroundSet (box 1)

theorem card_around (e : Edge) : (around e).card ≤ 324 := by
  apply card_image_le.trans
  rw [card_product,box,Fintype.card_piFinset]
  norm_num [Int.card_Icc]
  decide

def scope (C : Finset Edge) : Finset Edge :=
  C.biUnion around ∪ (range C.card).image axisEdge

theorem card_scope (C : Finset Edge) : (scope C).card ≤ 325 * C.card := by
  have h : (C.biUnion around).card ≤ C.card • (324 : ℕ) :=
    card_biUnion_le.trans (sum_le_card_nsmul C _ _ fun e _ => card_around e)
  rw [smul_eq_mul] at h
  have h' : ((range C.card).image axisEdge).card ≤ C.card :=
    card_image_le.trans_eq (card_range _)
  exact (card_union_le _ _).trans (by omega)

theorem mem_neighbourhood {U : Finset Site} {e f : Edge} (he : e ∈ C) (hf : Forward f.1 f.2)
    (hn : f.1 - e.1 ∈ U) :
    f ∈ C.biUnion (aroundSet U) ∪ (range C.card).image axisEdge := by
  apply mem_union_left
  apply mem_biUnion.mpr
  exact ⟨e,he,mem_aroundSet hf hn⟩

theorem mem_scope {e f : Edge} (he : e ∈ C) (hf : Forward f.1 f.2) (hn : Near e f) :
    f ∈ scope C := by
  unfold scope around
  exact mem_neighbourhood (U := box 1) (e := e) (f := f) he hf hn

theorem sub_scope (hc : C ⊆ plusBonds (box R)) : C ⊆ scope C := by
  intro e he
  exact mem_scope he (mem_plusBonds.mp (hc he)).1 (by simp [Near])

def code (E C : Finset Edge) : Finset (Finset Edge) :=
  E.powerset.filter fun P => C ⊆ P ∧ ∀ e ∈ scope C, e ∈ P → e ∈ C

theorem mem_code :
    P ∈ code E C ↔ P ⊆ E ∧ C ⊆ P ∧ ∀ e ∈ scope C, e ∈ P → e ∈ C := by
  simp only [code,mem_filter,mem_powerset]

theorem code_count (hE : E ⊆ plusBonds (box R)) (hc : C ⊆ E) :
    2 ^ (E \ scope C).card ≤ (code E C).card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun X => C ∪ X) ?_ ?_
  · intro X hX
    have hx := mem_powerset.mp hX
    refine mem_code.mpr ⟨union_subset hc (hx.trans sdiff_subset),subset_union_left,?_⟩
    intro e he h
    exact (mem_union.mp h).resolve_right (fun he' => (mem_sdiff.mp (hx he')).2 he)
  · have hinv (X : Finset Edge) (hx : X ⊆ E \ scope C) :
        (C ∪ X) \ C = X := by
      ext e
      refine ⟨fun h => (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2,
        fun h => mem_sdiff.mpr ⟨mem_union_right _ h,?_⟩⟩
      exact fun he => (mem_sdiff.mp (hx h)).2 (sub_scope (hc.trans hE) he)
    intro X hX Y hY he
    have eq := congrArg (fun P : Finset Edge => P \ C) he
    exact (hinv X (mem_powerset.mp hX)).symm.trans (eq.trans (hinv Y (mem_powerset.mp hY)))

theorem code_common (hE : E ⊆ plusBonds (box R)) (hc : C ∈ candidates E)
    (hp : P ∈ code E C)
    (hq : P ∈ code E D) (h : C.card ≤ D.card) :
    (C ∩ D).Nonempty := by
  obtain ⟨hs,hm⟩ := mem_candidates.mp hc
  obtain ⟨n,hn,he⟩ := hm.axis_lt (hs.trans hE)
  have hd : axisEdge n ∈ scope D :=
    mem_union_right _ (mem_image.mpr ⟨n,mem_range.mpr (hn.trans_le h),rfl⟩)
  exact ⟨axisEdge n,mem_inter.mpr ⟨he,(mem_code.mp hq).2.2 _ hd ((mem_code.mp hp).2.1 he)⟩⟩

theorem code_subset (hE : E ⊆ plusBonds (box R)) (hc : C ∈ candidates E)
    (hp : P ∈ code E C)
    (hq : P ∈ code E D) (hi : (C ∩ D).Nonempty) : C ⊆ D := by
  obtain ⟨hs,hm⟩ := mem_candidates.mp hc
  have hu : C ⊆ C ∩ D := by
    apply hm.connected hi inter_subset_left
    intro e he f hf hn
    have hf' := (mem_plusBonds.mp (hE (hs hf))).1
    exact mem_inter.mpr ⟨hf,(mem_code.mp hq).2.2 _ (mem_scope (mem_inter.mp he).2 hf' hn)
      ((mem_code.mp hp).2.1 hf)⟩
  exact hu.trans inter_subset_right

theorem code_disjoint (hE : E ⊆ plusBonds (box R)) :
    (↑(candidates E) : Set (Finset Edge)).PairwiseDisjoint
      (code E) := by
  intro C hc D hd hne
  refine disjoint_left.mpr ?_
  intro P hp hq
  have h : (C ∩ D).Nonempty := by
    rcases le_total C.card D.card with hl|hr
    · exact code_common hE hc hp hq hl
    · rw [inter_comm]; exact code_common hE hd hq hp hr
  apply hne
  exact Subset.antisymm (code_subset hE hc hp hq h)
    (code_subset hE hd hq hp (by rw [inter_comm]; exact h))

theorem total_code (hE : E ⊆ plusBonds (box R)) :
    (∑ C ∈ candidates E, (code E C).card) ≤
      2 ^ E.card := by
  rw [← card_biUnion (code_disjoint hE),← card_powerset]
  refine card_le_card fun P hP => ?_
  obtain ⟨C,_,hp⟩ := mem_biUnion.mp hP
  exact mem_powerset.mpr (mem_code.mp hp).1

end
end IsingLattice.Contour
