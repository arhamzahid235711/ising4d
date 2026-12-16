import Ising4D.formal.CJNFields
import Ising4D.formal.CJNJet

/-!
# From word derivatives to subsets of labelled occurrences

A word of distinct labels is mapped to the sites of the field insertions.
The sites may repeat. Restricting the word to a subset keeps its order.
The recursive shuffle product counts every choice exactly once.
-/

namespace IsingCurrent.CJN.Jet
noncomputable section
open Finset
variable {L V : Type*} [DecidableEq L]

theorem subset_insert {S : Finset L} {a : L} (ha : a ∉ S)
    (f : Finset L → ℝ) :
    ∑ A ∈ (insert a S).powerset, f A =
      (∑ A ∈ S.powerset, f A) + (∑ A ∈ S.powerset, f (insert a A)) := by
  have hn (A : Finset L) (hA : A ∈ S.powerset) : a ∉ A :=
    fun h => ha ((mem_powerset.mp hA) h)
  have hd : Disjoint S.powerset (S.powerset.image (insert a)) := by
    refine disjoint_left.mpr fun A hA h => ?_
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    exact hn _ hA (mem_insert_self _ _)
  rw [powerset_insert,sum_union hd,sum_image]
  intro A hA B hB h
  apply_fun (fun s : Finset L => s.erase a) at h
  simpa [erase_insert (hn A hA),erase_insert (hn B hB)] using h

def pick (w : List L) (A : Finset L) : List L := w.filter (fun i => decide (i ∈ A))

theorem pick_insert {w : List L} {a : L} (ha : a ∉ w) (A : Finset L) :
    pick w (insert a A) = pick w A := by
  apply List.filter_congr
  intro b hb
  have h : b ≠ a := fun e => ha (e ▸ hb)
  simp [h]

theorem pick_off {w : List L} {a : L} {A : Finset L} (ha : a ∉ w)
    (hA : A ⊆ w.toFinset) :
    pick (a :: w) A = pick w A := by
  have h : a ∉ A := fun h => ha (List.mem_toFinset.mp (hA h))
  simp [pick,h]

theorem pick_on {w : List L} {a : L} (ha : a ∉ w) (A : Finset L) :
    pick (a :: w) (insert a A) = a :: pick w A := by
  rw [← pick_insert ha A]
  simp [pick]

theorem pick_set {w : List L} {A : Finset L} (h : A ⊆ w.toFinset) :
    (pick w A).toFinset = A := by
  ext x
  simp only [pick,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp (fun hx => List.mem_toFinset.mp (h hx))

/-- Evaluation on the subword whose labels belong to A. -/
def onLabels (l : L → V) (w : List L) (f : Jet V) (A : Finset L) :=
  f ((pick w A).map l)

theorem mul_labels (l : L → V) (w : List L) (hw : w.Nodup) (f g : Jet V) :
    (f*g) (w.map l) = CJN.prod (onLabels l w f) (onLabels l w g) w.toFinset := by
  induction w generalizing f g with
  | nil => simp [CJN.prod,onLabels,pick]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.nodup_cons.mp hw
    have hs : a ∉ w.toFinset := by simpa using ha
    rw [List.map_cons,mul_cons,ih hw,ih hw,add_comm,List.toFinset_cons]
    unfold CJN.prod onLabels
    rw [subset_insert hs]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun A hA => ?_
      have h := mem_powerset.mp hA
      have hn : a ∉ A := fun h₁ => hs (h h₁)
      have he : insert a w.toFinset \ A = insert a (w.toFinset \ A) := by
        ext i
        by_cases hi : i = a <;> simp [hi,hn]
      rw [he,pick_off ha h,pick_on ha,List.map_cons,D_val]
    · refine sum_congr rfl fun A hA => ?_
      have he : insert a w.toFinset \ insert a A = w.toFinset \ A := by
        ext i
        by_cases hi : i = a <;> simp [hi,hs]
      rw [he,pick_on ha,List.map_cons,D_val,pick_off ha sdiff_subset]

end
end IsingCurrent.CJN.Jet
