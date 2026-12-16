import Ising4D.formal.HalfSpin
import Ising4D.formal.OutsideSource

/-!
# A finite graph folded about a separating mirror

The reflection acts on labelled bonds, possibly reversing their
endpoints. No occupied bond can jump from one open half to the
other. We keep both halves in the definition of the folded support.
Plane bonds may be doubled, which does not affect reaching the plane.
-/

namespace IsingCurrent

open CurrentSwitch Finset
open scoped Classical
noncomputable section

structure Folding {E V : Type*} (G : Bonds E V) (R : Mirror V) where
  bond : E → E
  twice : Function.Involutive bond
  ends : ∀ e,
    (R.reflect (G.left e) = G.left (bond e) ∧ R.reflect (G.right e) = G.right (bond e)) ∨
    (R.reflect (G.left e) = G.right (bond e) ∧ R.reflect (G.right e) = G.left (bond e))
  separated : ∀ e, R.Separated (G.left e) (G.right e)

namespace Folding

variable {E V : Type*} {G : Bonds E V} {R : Mirror V} (D : Folding G R)

def doubled (n : Counts E) : Counts E := n + n ∘ D.bond

def touch (n : Counts E) (x : V) : Prop :=
  ∃ z, R.height z = 0 ∧ Joined G (D.doubled n) x z

def wet (n : Counts E) : Set V := {x | D.touch n x}

def closure (n : Counts E) (x : V) : Set V :=
  {y | Joined G (D.doubled n) x y ∨ Joined G (D.doubled n) x (R.reflect y)}

def balanced (J : E → ℝ) : Prop := ∀ e, J (D.bond e) = J e

@[simp] theorem twice_apply (e : E) : D.bond (D.bond e) = e := D.twice e

@[simp] theorem doubled_bond (n : Counts E) (e : E) : D.doubled n (D.bond e) = D.doubled n e := by
  simp [doubled,add_comm]

theorem le_doubled (n : Counts E) : n ≤ D.doubled n := le_self_add

theorem touch_plane (n : Counts E) {x : V} (hx : R.height x = 0) :
    D.touch n x := ⟨x,hx,Joins.refl _ _ _ _⟩

theorem reflects (T : V → Prop) (e : E)
    (h : T (G.left (D.bond e)) ↔ T (G.right (D.bond e))) :
    T (R.reflect (G.left e)) ↔ T (R.reflect (G.right e)) := by
  rcases D.ends e with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]; exact h
  · rw [a,b]; exact h.symm

theorem reflect_joined (n : Counts E) {a x : V} (h : Joined G (D.doubled n) a x) :
    Joined G (D.doubled n) (R.reflect a) (R.reflect x) := by
  intro T ht
  exact h (fun u => T (R.reflect u)) (fun e he hi =>
    D.reflects T e (ht (D.bond e) (by rwa [doubled_bond]) hi))

theorem touch_reflect (n : Counts E) (x : V) :
    D.touch n (R.reflect x) ↔ D.touch n x := by
  have imp (z : V) (h : D.touch n z) : D.touch n (R.reflect z) := by
    obtain ⟨u,hu,h⟩ := h
    have h' := D.reflect_joined n h
    rw [R.plane u hu] at h'
    exact ⟨u,hu,h'⟩
  exact ⟨fun h => by simpa using imp _ h,imp _⟩

theorem touch_iff (n : Counts E) {x y : V} (h : Joined G (D.doubled n) x y) :
    D.touch n x ↔ D.touch n y := by
  constructor
  · rintro ⟨z,hz,hx⟩
    exact ⟨z,hz,h.symm.trans hx⟩
  · rintro ⟨z,hz,hy⟩
    exact ⟨z,hz,h.trans hy⟩

end Folding

end
end IsingCurrent
