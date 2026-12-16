import Ising4D.formal.CJNWord

/-!
# The summed many-visit bound

This reduction takes the coefficient comparison and marked lower
estimate as explicit inputs. It yields the ordered chain kernel
with cost at most (2p+1)!, already summed over all marker locations
and allowing arbitrary repetitions. No estimate of a terminal
correlation ratio or a spatial row sum enters at this stage.
-/

namespace IsingCurrent

open Finset CJN.Links
open scoped Classical
noncomputable section

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ) (P : Finset V) (w : V → ℝ)
variable (p : ℕ) (a y : V) (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z ∈ P, 0 ≤ w z)
variable {Φ : CJN.Jet V}

include hJ hw in
theorem word_chain (hc : Inputs Φ (fun x y => correlation G J (pair x y))) :
    (∑ ω, CJN.Links.weight a P w (labels p) ω *
      Φ (a :: y :: (((labels p).toList.map ω).flatMap (fun z => [z,z])))) ≤
      ((2*p+1).factorial : ℝ) * chainPower G J P w p a y := by
  have hm := labels_match p
  have hd := labels_fresh p
  have hp := locate_places p a y
  have he : ((none,false) : Label p) ≠ (none,true) := by simp
  have ht := coefficient_chain hc a P w hJ hw hm he hd hp
  rw [labels_card] at ht
  refine le_trans (le_of_eq ?_) ht
  refine sum_congr rfl fun ω _ => congrArg (CJN.Links.weight a P w (labels p) ω * ·) ?_
  exact (block_value hc.sym hp hm he hd ω).symm

theorem visit_expansion :
    (∑ K : Set V, clusterMass G J a y K * (∑ z ∈ P, w z * if z ∈ K then 1 else 0)^p) =
      ∑ ω, CJN.Links.weight a P w (labels p) ω *
        ∑ K : Set V, clusterMass G J a y K *
          (if ∀ z ∈ (labels p).toList.map ω, z ∈ K then (1:ℝ) else 0) := by
  have hs (K : Set V) := sum_marks a P w (fun z => if z ∈ K then 1 else 0) (labels p)
  have he (K : Set V) :
      (∑ z ∈ P, w z * if z ∈ K then (1:ℝ) else 0)^p =
        ∑ ω, CJN.Links.weight a P w (labels p) ω * ∏ A ∈ labels p, if ω A ∈ K then 1 else 0 := by
    simpa only [labels_card] using (hs K).symm
  simp_rw [he,marks_inside,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun K _ => ?_
  by_cases h : ∀ z ∈ (labels p).toList.map ω, z ∈ K <;> simp [h,mul_comm]

include hJ hw in
/-- The exact finite-graph marker moment inequality given the two
labelled coefficient estimates. The constant is explicit. -/
theorem chain_bound (hc : Inputs Φ (fun x y => correlation G J (pair x y)))
    (hl : ∀ zs : List V, (∑ K : Set V, clusterMass G J a y K *
      (if ∀ z ∈ zs, z ∈ K then (1:ℝ) else 0)) ≤
        Φ (a :: y :: zs.flatMap (fun z => [z,z]))) :
    ∑ K : Set V, clusterMass G J a y K * (∑ z ∈ P, w z * if z ∈ K then 1 else 0)^p ≤
      ((2*p+1).factorial : ℝ) * chainPower G J P w p a y := by
  rw [visit_expansion]
  refine le_trans ?_ (word_chain G J P w p a y hJ hw hc)
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hl _)
    (CJN.Links.weight_nonneg a P w (labels p) hw ω)

end
end IsingCurrent
