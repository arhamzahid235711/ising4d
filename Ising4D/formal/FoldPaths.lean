import Ising4D.formal.FoldWeight

/-!
# Reaching a separating plane

A path through a reflected pair can be stopped on first reaching
the plane. The argument uses a closed cut, so we never choose a
path using one colouring of the folded total.
-/

namespace IsingCurrent.Folding

open CurrentSwitch Finset
open scoped Classical
noncomputable section

variable {E V : Type*} {G : Bonds E V} {R : Mirror V} (D : Folding G R)

theorem clear_positive (N : Counts E) (hc : D.clear N) (e : E) (hf : D.front e)
    (he : 0 < D.doubled N e) : 0 < N e := by
  have hb : D.back (D.bond e) := by rwa [back,twice_apply]
  simpa only [doubled,Pi.add_apply,Function.comp_apply,hc _ hb,add_zero] using he

def reaches (N : Counts E) (x z : V) : Prop :=
  Joins G N (fun e => ¬D.front e) x z

theorem reach_height (N : Counts E) (x z : V) (hx : 0 ≤ R.height x) (h : D.reaches N x z) :
    0 ≤ R.height z := by
  have hc : ClosedFor G N (fun e => ¬D.front e) (fun u => 0 ≤ R.height u) := by
    intro e _ he
    have h' := D.front_nonneg e (not_not.mp he)
    exact iff_of_true h'.1 h'.2
  exact (h _ hc).mp hx

theorem reach_plane (N : Counts E) (x : V) (hc : D.clear N) (hx : 0 ≤ R.height x)
    (ht : D.touch N x) : ∃ z, R.height z = 0 ∧ D.reaches N x z := by
  by_contra hn
  have hp (u) (h : D.reaches N x u) : 0 < R.height u :=
    lt_of_le_of_ne (D.reach_height N x u hx h) (fun he => hn ⟨u,he.symm,h⟩)
  have hw : ClosedFor G (D.doubled N) (fun _ => False) (D.reaches N x) := by
    intro e he _
    constructor
    · intro hl
      have hf : D.front e := Or.inl (hp _ hl)
      exact Joins.trans hl (Joins.edge _ _ _ e (D.clear_positive N hc e hf he) (not_not.mpr hf))
    · intro hr
      have hf : D.front e := Or.inr (hp _ hr)
      exact Joins.trans hr
        (Joins.edge _ _ _ e (D.clear_positive N hc e hf he) (not_not.mpr hf)).symm
  obtain ⟨z,hz,ht⟩ := ht
  exact hn ⟨z,hz,(ht _ hw).mp (Joins.refl _ _ _ _)⟩

/-- This endpoint depends on the folded total alone. -/
def hitPoint (N : Counts E) (x : V) : V :=
  if h : ∃ z, R.height z = 0 ∧ D.reaches N x z then h.choose else x

theorem hitPoint_spec (N : Counts E) (x : V) (hc : D.clear N) (hx : 0 ≤ R.height x)
    (ht : D.touch N x) :
    R.height (D.hitPoint N x) = 0 ∧ D.reaches N x (D.hitPoint N x) := by
  have h := D.reach_plane N x hc hx ht
  rw [hitPoint,dif_pos h]
  exact h.choose_spec

theorem crossing (n : Counts E) (x y : V) (hx : 0 ≤ R.height x)
    (hy : R.height y ≤ 0) (h : Joined G n x y) : D.touch n x := by
  by_contra hn
  have hp (u) (hu : Joined G n x u) : R.height u ≠ 0 :=
    fun he => hn ⟨u,he,hu.mono (D.le_doubled n)⟩
  let C := fun u => Joined G n x u ∧ 0 < R.height u
  have hc : ClosedFor G n (fun _ => False) C := by
    intro e he _
    have he' := Joins.edge G n (fun _ => False) e he (by simp)
    have hs := D.separated e
    unfold Mirror.Separated at hs
    constructor
    · rintro ⟨hl,hp'⟩
      have hr := hl.trans he'
      have h' := hp _ hr
      exact ⟨hr,by omega⟩
    · rintro ⟨hr,hp'⟩
      have hl := hr.trans he'.symm
      have h' := hp _ hl
      exact ⟨hl,by omega⟩
  have hx' := hp x (Joins.refl _ _ _ _)
  have h' : C y := (h _ hc).mp ⟨Joins.refl _ _ _ _,by omega⟩
  exact (not_lt.mpr hy) h'.2

end
end IsingCurrent.Folding
