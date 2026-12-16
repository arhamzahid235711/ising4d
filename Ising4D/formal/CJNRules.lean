import Ising4D.formal.CJNResolve
import Ising4D.formal.CJNSymmetry

/-!
# Symmetric jets give labelled splitting rules

Permutation invariance justifies the choice of a fresh order of the
same labels at each split. Only the labels are distinct. The two
sites at the chosen labels may coincide.
-/

namespace IsingCurrent.CJN.Links

open Finset
open scoped Classical
noncomputable section

variable {L V : Type*}

/-- The input from coefficient comparison for a fixed graph. -/
structure Inputs (Φ : Jet V) (G : V → V → ℝ) : Prop where
  sym : Jet.Sym Φ
  nonneg : ∀ w, 0 ≤ Φ w
  parity : ∀ w, ¬Even w.length → Φ w = 0
  pair : ∀ x y, Φ [x,y] = G x y
  split : ∀ x y C, C ≠ [] → Φ (x::y::C) ≤ (Jet.D x Φ * Jet.D y Φ) C

/-- Evaluate on the occurrences of a label block in an arbitrary order. -/
def block (Φ : Jet V) (l : L → V) (A : Finset L) : ℝ :=
  Φ (A.toList.map l)

variable {Φ : Jet V} {G : V → V → ℝ} [DecidableEq L]
variable {i j : L} {A C : Finset L}

theorem block_insert (h : Jet.Sym Φ) (l : L → V) (hi : i ∉ A) :
    block Φ l (insert i A) = block (Jet.D (l i) Φ) l A :=
  h ((toList_insert hi).map l)

theorem block_word (h : Jet.Sym Φ) (l : L → V) {w : List L}
    (hw : w.Nodup) (hs : w.toFinset = A) :
    block Φ l A = Φ (w.map l) := by
  rw [← hs]
  exact h ((List.toFinset_toList hw).map l)

theorem block_pick (h : Jet.Sym Φ) (l : L → V) (hs : A ⊆ C) :
    Jet.onLabels l C.toList Φ A = block Φ l A := by
  have h' : A ⊆ C.toList.toFinset := by simpa only [toList_toFinset] using hs
  exact (block_word h l (w := Jet.pick C.toList A)
    (List.Nodup.filter _ (nodup_toList C)) (Jet.pick_set h')).symm

theorem block_pair (h : Inputs Φ G) (l : L → V) (hne : i ≠ j) :
    block Φ l {i,j} = G (l i) (l j) := by
  rw [block_word h.sym l (w := [i,j]) (by simp [hne]) (by simp)]
  exact h.pair _ _

theorem block_split (h : Inputs Φ G) (l : L → V) (hne : i ≠ j)
    (hi : i ∉ C) (hj : j ∉ C) (hc : C.Nonempty) :
    block Φ l (insert i (insert j C)) ≤
      ∑ A ∈ C.powerset, block Φ l (insert i A) * block Φ l (insert j (C \ A)) := by
  have hi' : i ∉ insert j C := by simp [hne,hi]
  have hn : C.toList.map l ≠ [] := by simp [hc.ne_empty]
  have he := h.split (l i) (l j) _ hn
  rw [Jet.mul_labels l C.toList (nodup_toList C),CJN.prod,toList_toFinset] at he
  rw [block_insert h.sym l hi',block_insert (h.sym.deriv _) l hj]
  refine he.trans_eq (sum_congr rfl fun A ha => ?_)
  have hA := mem_powerset.mp ha
  have hiA : i ∉ A := fun h' => hi (hA h')
  have hjA : j ∉ C \ A := fun h' => hj (mem_sdiff.mp h').1
  rw [block_pick (h.sym.deriv _) l hA,block_pick (h.sym.deriv _) l sdiff_subset,
    block_insert h.sym l hiA,block_insert h.sym l hjA]

theorem Inputs.rules (h : Inputs Φ G) (l : L → V) : Rules (block Φ l) := by
  refine ⟨fun _ => h.nonneg _,?_,fun _ _ _ => block_split h l⟩
  intro A ha
  exact h.parity _ (by simpa only [List.length_map,length_toList] using ha)

end
end IsingCurrent.CJN.Links
