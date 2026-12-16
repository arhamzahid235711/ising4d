import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
A fixed uncoloured total is regarded as a finite set of labelled edge units E.
Colour 1 of an edge is assigned to the first current and colour 0 to the second.
At fixed total each colouring has the same factorial weight. A proof that there
is a suitable toggle may use a colouring as witness. The bijection in the final
theorem uses one toggle for the entire total, never a rule varying with the
colouring being summed.
-/

namespace CurrentSwitch

abbrev Bits (α : Type*) := α → Fin 2

variable {E V : Type*}

/-- One distinguished end and the list of incident units at every vertex.
    No special property of the other end is needed. -/
structure Graph (E V : Type*) where
  left : E → V
  inc : V → Finset E

def second (c : Bits E) : Bits E := fun e => 1 - c e

def Graph.boundary (G : Graph E V) (c : Bits E) : Bits V :=
  fun v => ∑ e ∈ G.inc v, c e

theorem bit_cancel (x y : Fin 2) : x + y + y = x := by
  revert x y
  decide

theorem bit_second (x y : Fin 2) : 1 - (x + y) = (1 - x) + y := by
  revert x y
  decide

theorem add_cancel (c t : Bits E) : c + t + t = c := by
  funext e
  exact bit_cancel (c e) (t e)

theorem second_add (c t : Bits E) : second (c + t) = second c + t := by
  funext e
  exact bit_second (c e) (t e)

def toggle (t : Bits E) : Bits E ≃ Bits E where
  toFun c := c + t
  invFun c := c + t
  left_inv c := add_cancel c t
  right_inv c := add_cancel c t

theorem boundary_add (G : Graph E V) (c t : Bits E) :
    G.boundary (c + t) = G.boundary c + G.boundary t := by
  funext v
  simp [Graph.boundary, Finset.sum_add_distrib]

def HasSources (G : Graph E V) (A B : Bits V) (c : Bits E) : Prop :=
  G.boundary c = A ∧ G.boundary (second c) = B

theorem source_change (G : Graph E V) (A B D : Bits V) (c t : Bits E)
    (ht : G.boundary t = D) :
    HasSources G A B c ↔ HasSources G (A + D) (B + D) (c + t) := by
  simp [HasSources, second_add, boundary_add, ht]

/-- S is a union of components in the specified single colour. -/
def ClosedOn (G : Graph E V) (c : Bits E) (S : V → Prop) : Prop :=
  ∀ v e, e ∈ G.inc v → c e ≠ 0 → (S (G.left e) ↔ S v)

noncomputable def cut {α : Type*} (S : α → Prop) (c : Bits α) : Bits α := by
  classical
  exact fun a => if S a then c a else 0

theorem boundary_cut (G : Graph E V) (c : Bits E) (S : V → Prop)
    (hS : ClosedOn G c S) :
    G.boundary (cut (S ∘ G.left) c) = cut S (G.boundary c) := by
  classical
  funext v
  calc
    _ = ∑ e ∈ G.inc v, (if S v then c e else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hz : c e = 0
      · simp [cut, hz]
      · simp [cut, hS v e he hz]
    _ = _ := by
      by_cases hv : S v <;> simp [hv, cut, Graph.boundary]

def GoodToggle (G : Graph E V) (I O : E → Prop) (D : Bits V) (t : Bits E) : Prop :=
  G.boundary t = D ∧ (∀ e, I e → t e = 0) ∧ (∀ e, O e → t e = 1)

/-- Choosing whole single-colour components on one witnessing colouring
    establishes existence of the toggle, including the prescribed edge values. -/
theorem from_components (G : Graph E V) (I O : E → Prop)
    (c : Bits E) (S T : V → Prop) (D : Bits V)
    (hS : ClosedOn G c S) (hT : ClosedOn G (second c) T)
    (hin : ∀ e, I e → ¬S (G.left e) ∧ ¬T (G.left e))
    (hout : ∀ e, O e → S (G.left e) ∧ T (G.left e))
    (hD : cut S (G.boundary c) + cut T (G.boundary (second c)) = D) :
    ∃ t, GoodToggle G I O D t := by
  classical
  refine ⟨cut (S ∘ G.left) c + cut (T ∘ G.left) (second c), ?_, ?_, ?_⟩
  · rw [boundary_add, boundary_cut G c S hS, boundary_cut G (second c) T hT, hD]
  · intro e he
    obtain ⟨hs,ht⟩ := hin e he
    simp [cut, hs, ht]
  · intro e he
    obtain ⟨hs,ht⟩ := hout e he
    simp [cut, second, hs, ht]

variable {M : Type*}

def Reads (I O : E → Prop) (F : Bits E → Bits E → M) : Prop :=
  ∀ x y x' y', (∀ e, I e → x e = x' e) → (∀ e, O e → y e = y' e) →
      F x y = F x' y'

theorem read_switch (G : Graph E V) (I O : E → Prop) (D : Bits V)
    (F : Bits E → Bits E → M) (hF : Reads I O F) (c t : Bits E)
    (ht : GoodToggle G I O D t) :
    F c c = F (c+t) (second (c+t)) := by
  apply hF
  · intro e he
    simp [ht.2.1 e he]
  · intro e he
    have aux : ∀ a : Fin 2, 1 - (a+1) = a := by decide
    simp [second, ht.2.2 e he, aux]

variable [AddCommMonoid M]

noncomputable def restricted (G : Graph E V) (A B : Bits V)
    (F : Bits E → M) (c : Bits E) : M := by
  classical
  exact if HasSources G A B c then F c else 0

/-- Transfer the inner and outer parts of one current to two independent
    colour labels on the switched side. The identity is per labelled total. -/
theorem constrained_switch [Fintype E] [DecidableEq E]
    (G : Graph E V) (I O : E → Prop) (A B D : Bits V)
    (F : Bits E → Bits E → M) (hF : Reads I O F)
    (hex : ∃ t, GoodToggle G I O D t) :
    (∑ c, restricted G A B (fun k => F k k) c) =
      ∑ c, restricted G (A+D) (B+D) (fun k => F k (second k)) c := by
  classical
  obtain ⟨t, ht⟩ := hex
  apply Fintype.sum_equiv (toggle t)
  intro c
  change restricted _ _ _ _ c = restricted _ _ _ _ (c+t)
  unfold restricted
  simp only [← source_change G A B D c t ht.1]
  rw [read_switch G I O D F hF c t ht]

/-- For the exceptional totals one still has equality of the untested
    masses whenever an ordinary boundary toggle exists. -/
theorem unrestricted_switch [Fintype E] [DecidableEq E]
    (G : Graph E V) (A B D : Bits V) (w : M) (hex : ∃ t, G.boundary t = D) :
    (∑ c, restricted G A B (fun _ => w) c) =
      ∑ c, restricted G (A+D) (B+D) (fun _ => w) c := by
  apply constrained_switch G (fun _ => False) (fun _ => False)
    A B D (fun _ _ => w)
  · intro _ _ _ _ _ _
    rfl
  · obtain ⟨t, ht⟩ := hex
    exact ⟨t, ht, fun _ h => h.elim, fun _ h => h.elim⟩

#print axioms unrestricted_switch
#print axioms from_components
#print axioms constrained_switch

end CurrentSwitch
