import Ising4D.formal.CJNSplit
import Ising4D.formal.ManyVisit

/-!
# Many visits with an explicit summed chain cost

This statement includes the coefficient comparison for the actual
spin measure. It keeps the gain of two per mark from the lower
bound and the single factorial from the ordered partition proof.
-/

namespace IsingCurrent
noncomputable section
open Finset CJN.Links
open scoped Classical
variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V]
  (G : Bonds E V) (J : E → ℝ) (P : Finset V) (w : V → ℝ) (p : ℕ) (a y : V)

theorem chain_bound_with_pairs (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z ∈ P, 0 ≤ w z) :
    2^p * (∑ K : Set V, clusterMass G J a y K *
      (∑ z ∈ P, w z * if z ∈ K then 1 else 0)^p) ≤
      ((2*p+1).factorial : ℝ) * chainPower G J P w p a y := by
  rw [visit_expansion,mul_sum]
  refine le_trans ?_ (word_chain G J P w p a y hJ hw (CJN.inputs G J hJ))
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (CJN.Links.weight_nonneg a P w (labels p) hw ω)
  simpa only [List.length_map,length_toList,labels_card] using
    CJN.marked_lower G J hJ a y ((labels p).toList.map ω)

theorem chain_bound_actual (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z ∈ P, 0 ≤ w z) :
    ∑ K : Set V, clusterMass G J a y K *
      (∑ z ∈ P, w z * if z ∈ K then 1 else 0)^p ≤
      ((2*p+1).factorial : ℝ) * chainPower G J P w p a y := by
  obtain ⟨Φ,hΦ,hm⟩ := CJN.coefficients G J hJ
  exact chain_bound G J P w p a y hJ hw hΦ (hm a y)

end
end IsingCurrent
