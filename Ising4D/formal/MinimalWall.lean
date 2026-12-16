import Ising4D.formal.Contour

/-!
# Minimal contours around the origin

A minimal closed set with odd ray count cannot split into two sets
separated by more than one lattice spacing. Each part would be closed
on its own, and one would still have odd ray count. This gives the
connectivity needed for the count without choosing a simple surface.
-/

namespace IsingLattice.Contour
noncomputable section
open CurrentSwitch Finset
open scoped Classical

variable {R : ℕ} {C D : Finset Edge}

theorem ray_wall (σ : Bits (box R)) (x : Site) : ray (wall σ) x = extBit σ x := by
  refine from_right 0 R (fun y => ray (wall σ) y = extBit σ y) ?_ ?_ x
  · intro y hy
    have ho : y ∉ box R := fun h => not_le_of_gt hy (mem_box.mp h 0).2
    rw [ray_zero (wall_sub σ) y (.inl hy),extBit_out σ ho]
  · intro y ih
    have h := ray_step (wall σ) y
    rw [ih,wall_mark] at h
    exact add_right_cancel h

def Cuts (C : Finset Edge) : Prop := Closed C ∧ ray C 0 = 1

structure Minimal (C : Finset Edge) : Prop where
  cuts : Cuts C
  minimal : ∀ D ⊂ C, ¬ Cuts D

theorem exists_minimal (h : Cuts C) : ∃ D ⊆ C, Minimal D := by
  let L := C.powerset.filter Cuts
  have hC : C ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image L card ⟨C,hC⟩
  have hsub := mem_powerset.mp (mem_filter.mp hD).1
  refine ⟨D,hsub,(mem_filter.mp hD).2,?_⟩
  intro E hE hcut
  have h' : E ∈ L := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans (ssubset_def.mp hE).1 hsub),hcut⟩
  exact not_le_of_gt (card_lt_card hE) (hmin E h')

theorem minus_has_minimal (σ : Bits (box R)) (hm : extBit σ 0 = 1) :
    ∃ C ⊆ wall σ, Minimal C :=
  exists_minimal ⟨wall_closed σ, (ray_wall σ 0).trans hm⟩

def Near (e f : Edge) : Prop := f.1 - e.1 ∈ box 1

theorem near_iff (e f : Edge) :
    Near e f ↔ ∀ j : Fin 4, e.1 j ≤ f.1 j + 1 ∧ f.1 j ≤ e.1 j + 1 := by
  simp only [Near,mem_box,Pi.sub_apply,Nat.cast_one]
  exact forall_congr' fun _ => by omega

theorem Near.symm {e f : Edge} (h : Near e f) : Near f e :=
  (near_iff _ _).mpr fun j => ((near_iff _ _).mp h j).symm

def UnitCell (x : Site) (e : Edge) : Prop := ∀ j, x j ≤ e.1 j ∧ e.1 j ≤ x j + 1

theorem near_cell {x : Site} {e f : Edge} (he : UnitCell x e) (hf : UnitCell x f) :
    Near e f :=
  (near_iff e f).mpr fun j => by have := he j; have := hf j; omega

theorem cell_base (x : Site) (i : Fin 4) : UnitCell x (bond x i) :=
  fun _ => ⟨le_rfl,by simp [bond]⟩

theorem cell_shift (x : Site) (i j : Fin 4) : UnitCell x (bond (x+step i) j) := by
  intro k
  simp only [bond,Pi.add_apply,step]
  split <;> omega

theorem closed_part (hc : Closed C) (hsub : D ⊆ C)
    (hs : ∀ e ∈ D, ∀ f ∈ C, Near e f → f ∈ D) : Closed D := by
  intro x i
  by_cases h : ∃ e ∈ D, UnitCell x e
  · obtain ⟨e,he,hx⟩ := h
    have hsame (y : Site) (j : Fin 4) (hy : UnitCell x (bond y j)) :
        mark D y j = mark C y j := by
      have hh : bond y j ∈ D ↔ bond y j ∈ C :=
        ⟨fun h => hsub h,fun h => hs e he _ h (near_cell hx hy)⟩
      simp only [mark,hh]
    rw [hsame x i (cell_base _ _),hsame _ i (cell_shift _ _ _),
      hsame x 0 (cell_base _ _),hsame _ 0 (cell_shift _ _ _)]
    exact hc x i
  · have hzero (y : Site) (j : Fin 4) (hy : UnitCell x (bond y j)) :
        mark D y j = 0 := if_neg (fun hu => h ⟨_,hu,hy⟩)
    rw [hzero x i (cell_base _ _),hzero _ i (cell_shift _ _ _),
      hzero x 0 (cell_base _ _),hzero _ 0 (cell_shift _ _ _)]

theorem Minimal.connected (hm : Minimal C) (hd : D.Nonempty) (hsub : D ⊆ C)
    (hs : ∀ e ∈ D, ∀ f ∈ C, Near e f → f ∈ D) : C ⊆ D := by
  by_contra h
  have hd0 : ray D 0 = 0 := by
    rcases bit_cases (ray D 0) with h0|h0
    · exact h0
    · exact (hm.minimal D (ssubset_def.mpr ⟨hsub,h⟩)
        ⟨closed_part hm.cuts.1 hsub hs,h0⟩).elim
  have he : ray (C \ D) 0 + ray D 0 = ray C 0 :=
    sum_sdiff hsub (f := fun e => if onRay 0 e then (1 : Fin 2) else 0)
  rw [hd0,add_zero,hm.cuts.2] at he
  have hn : ¬ C ⊆ C \ D := by
    obtain ⟨e,h0⟩ := hd
    exact fun ht => (mem_sdiff.mp (ht (hsub h0))).2 h0
  apply hm.minimal _ (ssubset_def.mpr ⟨sdiff_subset,hn⟩)
  refine ⟨closed_part hm.cuts.1 sdiff_subset ?_,he⟩
  intro e h1 f h2 h3
  exact mem_sdiff.mpr ⟨h2,fun hf => (mem_sdiff.mp h1).2
    (hs f hf e (mem_sdiff.mp h1).1 h3.symm)⟩

def axisEdge (n : ℕ) : Edge := bond (fun i => if i = 0 then n else 0) 0

theorem Minimal.axis (hm : Minimal C) : ∃ n, axisEdge n ∈ C := by
  have hp : ∃ e ∈ C, onRay 0 e := by
    by_contra! h
    have hz : ray C 0 = 0 := sum_eq_zero fun e he => if_neg (h e he)
    exact zero_ne_one (hz.symm.trans hm.cuts.2)
  obtain ⟨e,he,hr⟩ := hp
  refine ⟨(e.1 0).toNat,?_⟩
  have h : e.1 = fun i => if i = 0 then ((e.1 0).toNat : ℤ) else 0 := by
    funext i
    by_cases hi : i = 0
    · subst i
      rw [if_pos rfl,Int.toNat_of_nonneg hr.2.2]
    · exact (hr.2.1 i hi).trans (if_neg hi).symm
  have heq : e = axisEdge (e.1 0).toNat := Prod.ext h (hr.1.trans (by
    change e.1 + step 0 = _ + step 0
    exact congrArg (· + step 0) h))
  exact heq ▸ he

theorem Minimal.left (hm : Minimal C) (hc : C ⊆ plusBonds (box R)) :
    ∃ e ∈ C, e.1 0 < 0 := by
  by_contra! h
  let x : Site := fun i => if i = 0 then -(R : ℤ)-1 else 0
  have ho : x ∉ box R := by
    intro hx
    have := (mem_box.mp hx 0).1
    simp [x] at this
  have he : ray C x = ray C 0 := by
    refine sum_congr rfl fun e he => ?_
    have h0 := h e he
    have hx : x 0 ≤ e.1 0 := by simp [x]; omega
    have hj (j : Fin 4) (hne : j ≠ 0) : x j = (0 : Site) j := by simp [x,hne]
    have hr : onRay x e ↔ onRay 0 e :=
      ⟨fun hu => ⟨hu.1,fun j h' => (hu.2.1 j h').trans (hj j h'),h0⟩,
       fun hu => ⟨hu.1,fun j h' => (hu.2.1 j h').trans (hj j h').symm,hx⟩⟩
    simp only [hr]
  exact zero_ne_one ((ray_exterior hc hm.cuts.1 x ho).symm.trans (he.trans hm.cuts.2))

theorem Minimal.axis_lt (hm : Minimal C) (hc : C ⊆ plusBonds (box R)) :
    ∃ n < C.card, axisEdge n ∈ C := by
  obtain ⟨n,hn⟩ := hm.axis
  obtain ⟨e,he,hl⟩ := hm.left hc
  have h0 : (axisEdge n).1 0 = (n : ℤ) := by simp [axisEdge,bond]
  have hs : Icc (0 : ℤ) n ⊆ C.image (fun f => f.1 0) := by
    intro k hk
    have hu := mem_Icc.mp hk
    by_contra h
    have hne (f : Edge) (hf : f ∈ C) : f.1 0 ≠ k := by
      intro heq
      exact h (mem_image.mpr ⟨f,hf,heq⟩)
    let D := C.filter (fun f => f.1 0 < k)
    have hd : D.Nonempty := ⟨e,mem_filter.mpr ⟨he,hl.trans_le hu.1⟩⟩
    have hsub : C ⊆ D := by
      apply hm.connected hd (filter_subset _ _)
      intro a ha b hb hab
      refine mem_filter.mpr ⟨hb,?_⟩
      have ha' := (mem_filter.mp ha).2
      have hb' := hne b hb
      have he' := ((near_iff _ _).mp hab 0).2
      omega
    have ht := (mem_filter.mp (hsub hn)).2
    omega
  have hb := (card_le_card hs).trans card_image_le
  rw [Int.card_Icc] at hb
  exact ⟨n,by omega,hn⟩

end
end IsingLattice.Contour
