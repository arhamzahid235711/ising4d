import Ising4D.formal.CJNReal

/-!
# The field switching identity in the labelled shuffle ring

Write a word in terms of its distinct positions. The complement
factor sees no field variable on the revealed component. Only the
partition-function normalization of that complement occurs in its
correlations.
-/

namespace IsingCurrent.CJN
noncomputable section
open CurrentSwitch Finset Jet
open scoped Classical
variable {V E L : Type*}

theorem prod_eq_on [DecidableEq L] {S : Finset L} {f g f' g' : Finset L → ℝ}
    (hf : ∀ A ⊆ S, f A = f' A) (hg : ∀ A ⊆ S, g A = g' A) :
    CJN.prod f g S = CJN.prod f' g' S := by
  unfold CJN.prod
  exact sum_congr rfl fun A h => congrArg₂ (· * ·) (hf A (mem_powerset.mp h)) (hg _ sdiff_subset)

variable (G : Bonds E V) [Fintype E] [DecidableEq V] (J : E → ℝ)

def realOut (K : Set V) : Jet V := keep K (realJet G (eraseSites G K J))

theorem realOut_labels [DecidableEq L] (l : L → V) (w : List L) (h : w.Nodup)
    (K : Set V) (A : Finset L) (ha : A ⊆ w.toFinset) :
    onLabels l w (realOut G J K) A = outside G J l K A := by
  have he : (∀ v ∈ (pick w A).map l, v ∉ K) ↔ (∀ i ∈ A, l i ∉ K) := by
    constructor
    · intro hv i hi
      have ht : i ∈ pick w A := List.mem_toFinset.mp (by rw [pick_set ha]; exact hi)
      exact hv _ (List.mem_map_of_mem ht)
    · intro hi v hv
      obtain ⟨i,hj,rfl⟩ := List.mem_map.mp hv
      exact hi _ (by rw [← pick_set ha]; exact List.mem_toFinset.mpr hj)
  simp only [onLabels,realOut,keep_val,outside,g,he,realJet_val,wordMask_pick l w h A ha]

variable [Fintype V]

theorem leibniz_cjn [DecidableEq L] (l : L → V) (w : List L) (h : w.Nodup)
    (x y : V) (hJ : ∀ e, 0 ≤ J e) :
    ((D y (D x (realJet G J)) * realJet G J) -
      (D x (realJet G J) * D y (realJet G J))) (w.map l) =
      (∑ K : Set V, C (clusterMass G J x y K) *
        (realOut G J K * realOut G J K) : Jet V) (w.map l) := by
  have h₀ (A : Finset L) (ha : A ⊆ w.toFinset) :
      onLabels l w (realJet G J) A = g G J l A :=
    congrArg (correlation G J) (wordMask_pick l w h A ha)
  have h₁ (z : V) (A : Finset L) (ha : A ⊆ w.toFinset) :
      onLabels l w (D z (realJet G J)) A = g₁ G J l z A := by
    simp only [onLabels,D_val,realJet_val,wordMask_cons,wordMask_pick l w h A ha,g₁]
  have h₂ (A : Finset L) (ha : A ⊆ w.toFinset) :
      onLabels l w (D y (D x (realJet G J))) A = g₂ G J l x y A := by
    simp only [onLabels,D_val,realJet_pair,wordMask_pick l w h A ha,g₂]
  rw [val_sub,mul_labels l w h,mul_labels l w h,prod_eq_on h₂ h₀,
    prod_eq_on (h₁ x) (h₁ y), cjn G J l x y w.toFinset hJ,val_sum]
  refine sum_congr rfl fun K _ => ?_
  rw [C_mul,mul_labels l w h,prod_eq_on (realOut_labels G J l w h K)
    (realOut_labels G J l w h K)]

theorem jet_cjn (x y : V) (hJ : ∀ e, 0 ≤ J e) :
    D y (D x (realJet G J)) * realJet G J -
      D x (realJet G J) * D y (realJet G J) =
      ∑ K : Set V, C (clusterMass G J x y K) * (realOut G J K * realOut G J K) := by
  ext w
  have ht := leibniz_cjn G J w.get (List.finRange w.length) (List.nodup_finRange _) x y hJ
  rw [List.finRange_map_get] at ht
  exact ht

end
end IsingCurrent.CJN
