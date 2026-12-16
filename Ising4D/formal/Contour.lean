import Ising4D.formal.PlusGraph
import Mathlib.Tactic.Abel

/-!
# Integrating a finite interface on the lattice

Edges are the very same oriented representatives as in the spin
Hamiltonian. A subset of the bonds of a plus box is the disagreement
set of a spin configuration if its parity vanishes around every
coordinate square. Only squares containing the first axis are needed.
Sum along a positive ray, then transport its discrete differences back
from infinity. The extra transverse direction ensures that the resulting
bits vanish on the whole exterior.
-/

namespace IsingLattice.Contour
noncomputable section
open CurrentSwitch IsingCurrent Finset
open scoped Classical

abbrev Edge := Site × Site

def bond (x : Site) (i : Fin 4) : Edge := (x,x + step i)

def mark (C : Finset Edge) (x : Site) (i : Fin 4) : Fin 2 :=
  if bond x i ∈ C then 1 else 0

def extBit {S : Finset Site} (σ : Bits S) (x : Site) : Fin 2 :=
  if h : x ∈ S then σ ⟨x,h⟩ else 0

@[simp] theorem extBit_in {S : Finset Site} (σ : Bits S) {x : Site} (hx : x ∈ S) :
    extBit σ x = σ ⟨x,hx⟩ := dif_pos hx

theorem extBit_out {S : Finset Site} (σ : Bits S) {x : Site} (hx : x ∉ S) :
    extBit σ x = 0 := dif_neg hx

theorem sign_extBit {S : Finset Site} (σ : Bits S) (x : Site) :
    sign (extBit σ x) = exteriorPlus S σ x := by
  by_cases h : x ∈ S
  · simp [extBit,exteriorPlus,h]
  · simp [extBit,exteriorPlus,h]

def wall {S : Finset Site} (σ : Bits S) : Finset Edge :=
  (plusBonds S).filter fun e => extBit σ e.1 + extBit σ e.2 = 1

theorem wall_sub {S : Finset Site} (σ : Bits S) : wall σ ⊆ plusBonds S :=
  filter_subset _ _

theorem wall_bond {S : Finset Site} (σ : Bits S) (x : Site) (i : Fin 4) :
    bond x i ∈ wall σ ↔ extBit σ x + extBit σ (x+step i) = 1 := by
  rw [wall,mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨mem_plusBonds.mpr ⟨⟨i,rfl⟩,?_⟩,h⟩⟩
  change x ∈ S ∨ x+step i ∈ S
  by_contra! hn
  rw [extBit_out σ hn.1,extBit_out σ hn.2,zero_add] at h
  exact zero_ne_one h

theorem bit_cases (b : Fin 2) : b = 0 ∨ b = 1 := by revert b; decide

theorem wall_mark {S : Finset Site} (σ : Bits S) (x : Site) (i : Fin 4) :
    mark (wall σ) x i = extBit σ x + extBit σ (x+step i) := by
  simp only [mark,wall_bond]
  rcases bit_cases (extBit σ x + extBit σ (x+step i)) with h|h <;> simp [h]

def Closed (C : Finset Edge) : Prop :=
  ∀ (x : Site) (i : Fin 4),
    mark C x i + mark C (x+step 0) i = mark C x 0 + mark C (x+step i) 0

theorem wall_closed {S : Finset Site} (σ : Bits S) : Closed (wall σ) := by
  intro x i
  simp only [wall_mark,add_right_comm x (step i) (step 0)]
  abel

def onRay (x : Site) (e : Edge) : Prop :=
  e.2 = e.1 + step 0 ∧ (∀ i : Fin 4, i ≠ 0 → e.1 i = x i) ∧ x 0 ≤ e.1 0

def ray (C : Finset Edge) (x : Site) : Fin 2 := ∑ e ∈ C, if onRay x e then 1 else 0

theorem ray_succ (x : Site) (e : Edge) :
    onRay x e ↔ e = bond x 0 ∨ onRay (x+step 0) e := by
  have h (i : Fin 4) (hi : i ≠ 0) : (x+step 0) i = x i := by simp [step,hi]
  constructor
  · intro he
    by_cases he0 : e.1 0 = x 0
    · have hl : e.1 = x := by
        funext j
        by_cases hj : j = 0
        · exact hj.symm ▸ he0
        · exact he.2.1 j hj
      exact Or.inl (Prod.ext hl (he.1.trans (by rw [hl]; rfl)))
    · refine Or.inr ⟨he.1,fun i hi => (he.2.1 i hi).trans (h i hi).symm, ?_⟩
      rw [Pi.add_apply,step_self]
      have := he.2.2
      omega
  · rintro (rfl|he)
    · exact ⟨rfl,fun _ _ => rfl,le_rfl⟩
    · refine ⟨he.1,fun i hi => (he.2.1 i hi).trans (h i hi),?_⟩
      have := he.2.2
      rw [Pi.add_apply,step_self] at this
      omega

theorem ray_step (C : Finset Edge) (x : Site) :
    ray C x + ray C (x+step 0) = mark C x 0 := by
  rw [ray,ray,← sum_add_distrib]
  trans ∑ e ∈ C, if e = bond x 0 then (1 : Fin 2) else 0
  · refine sum_congr rfl fun e _ => ?_
    by_cases he : e = bond x 0
    · have hn : ¬onRay (x+step 0) e := by
        intro h
        have := h.2.2
        simp [he,bond] at this
      rw [if_pos ((ray_succ _ _).mpr (.inl he)),if_neg hn,if_pos he,add_zero]
    · by_cases hn : onRay (x+step 0) e
      · rw [if_pos ((ray_succ _ _).mpr (.inr hn)),if_pos hn,if_neg he]
        decide
      · rw [if_neg (mt (ray_succ _ _).mp (not_or.mpr ⟨he,hn⟩)),if_neg hn,if_neg he,
            add_zero]
  · simp [mark]

variable {C : Finset Edge} {R : ℕ}

theorem ray_zero (hc : C ⊆ plusBonds (box R)) (x : Site)
    (ho : R < x 0 ∨ ∃ j : Fin 4, j ≠ 0 ∧ (x j < -(R : ℤ) ∨ R < x j)) : ray C x = 0 := by
  refine sum_eq_zero fun e he => if_neg ?_
  intro hh
  have hu := (mem_plusBonds.mp (hc he)).2
  rcases ho with h|⟨j,hj,h⟩
  · have h1 := hh.2.2
    rcases hu with hu|hu
    · have := mem_box.mp hu 0; omega
    · have := mem_box.mp hu 0
      rw [hh.1,Pi.add_apply,step_self] at this
      omega
  · rcases hu with hu|hu
    · have := mem_box.mp hu j
      rw [hh.2.1 j hj] at this
      omega
    · have := mem_box.mp hu j
      simp only [hh.1,Pi.add_apply,hh.2.1 j hj,step, if_neg hj,add_zero] at this
      omega

/-- Backwards induction in one coordinate with a fixed terminal hyperplane. -/
theorem from_right (i : Fin 4) (a : ℤ) (P : Site → Prop)
    (hi : ∀ x : Site, a < x i → P x)
    (hd : ∀ x : Site, P (x+step i) → P x) (x : Site) : P x := by
  suffices ∀ n : ℕ, ∀ y : Site, a < y i + n → P y from
    this (a+1-x i).toNat x (by omega)
  intro n
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    intro y hy
    apply hd
    apply ih
    rw [Pi.add_apply,step_self]
    omega

theorem ray_gradient (hc : C ⊆ plusBonds (box R)) (hp : Closed C)
    (x : Site) (i : Fin 4) :
    ray C x + ray C (x+step i) = mark C x i := by
  refine from_right 0 R (fun z => ray C z + ray C (z+step i) = mark C z i) ?_ ?_ x
  · intro z hz
    have hz' : (R : ℤ) < (z+step i) 0 := by
      simp only [Pi.add_apply,step]
      split <;> omega
    have hn : bond z i ∉ C := by
      intro h
      have hu := (mem_plusBonds.mp (hc h)).2
      change z ∈ box R ∨ z+step i ∈ box R at hu
      rcases hu with hu|hu
      · exact not_le_of_gt hz (mem_box.mp hu 0).2
      · exact not_le_of_gt hz' (mem_box.mp hu 0).2
    rw [ray_zero hc z (.inl hz),ray_zero hc _ (.inl hz'),mark,if_neg hn,zero_add]
  · intro z hn
    have h := hp z i
    rw [← ray_step, ← ray_step, ← hn, add_right_comm z (step i) (step 0)] at h
    apply add_right_cancel (b := ray C (z+step 0) + ray C (z+step 0+step i))
    exact Eq.trans (by abel) h.symm

theorem ray_exterior (hc : C ⊆ plusBonds (box R)) (hp : Closed C) (x : Site)
    (hx : x ∉ box R) : ray C x = 0 := by
  by_cases h : (R : ℤ) < x 0 ∨ ∃ j : Fin 4, j ≠ 0 ∧ (x j < -(R : ℤ) ∨ R < x j)
  · exact ray_zero hc x h
  have hx0 : x 0 < -(R : ℤ) := by
    by_contra! hn
    apply hx
    refine mem_box.mpr fun i => ?_
    by_cases hi : i = 0
    · subst i; exact ⟨hn,le_of_not_gt (not_or.mp h).1⟩
    · have hu : ¬ (x i < -(R : ℤ) ∨ R < x i) := fun h1 => (not_or.mp h).2 ⟨i,hi,h1⟩
      omega
  refine from_right 1 R (fun z => z 0 < -(R : ℤ) → ray C z = 0) ?_ ?_ x hx0
  · exact fun z hz _ => ray_zero hc z (.inr ⟨1,by decide,.inr hz⟩)
  · intro z hnext hz
    have hz' : (z+step 1) 0 < -(R : ℤ) := by simpa [step] using hz
    have hn : bond z 1 ∉ C := by
      intro h1
      have hu := (mem_plusBonds.mp (hc h1)).2
      change z ∈ box R ∨ z+step 1 ∈ box R at hu
      rcases hu with hu|hu
      · exact not_le_of_gt hz (mem_box.mp hu 0).1
      · exact not_le_of_gt hz' (mem_box.mp hu 0).1
    have hd := ray_gradient hc hp z 1
    rw [hnext hz',add_zero,mark,if_neg hn] at hd
    exact hd

def integrate (R : ℕ) (C : Finset Edge) : Bits (box R) := fun x => ray C x.val

theorem ext_integrate (hc : C ⊆ plusBonds (box R)) (hp : Closed C) (x : Site) :
    extBit (integrate R C) x = ray C x := by
  by_cases hx : x ∈ box R
  · rw [extBit_in _ hx]; rfl
  · rw [extBit_out _ hx,ray_exterior hc hp _ hx]

theorem wall_integrate (hc : C ⊆ plusBonds (box R)) (hp : Closed C) :
    wall (integrate R C) = C := by
  ext e
  by_cases he : e ∈ plusBonds (box R)
  · obtain ⟨i,hi⟩ := (mem_plusBonds.mp he).1
    have h : e = bond e.1 i := Prod.ext rfl hi
    conv => lhs; rw [h]
    rw [wall_bond,ext_integrate hc hp,ext_integrate hc hp,ray_gradient hc hp,mark,← h]
    simp
  · exact iff_of_false (fun hu => he (wall_sub _ hu)) (fun hu => he (hc hu))

end
end IsingLattice.Contour
