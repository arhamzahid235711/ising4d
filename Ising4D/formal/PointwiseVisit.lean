import Ising4D.formal.CJNOrder
import Mathlib.Data.Fintype.Perm

/-!
# A pointwise chain bound and arbitrary weighted repetitions

A single order of the labels suffices after averaging over an
arbitrary finite nonnegative measure on assignments. The order
may depend on that measure, but is independent of its sampled
assignment. Choosing a point mass gives the pointwise estimate.
-/

namespace IsingCurrent

open Finset CJN.Links
open scoped Classical
noncomputable section

variable {E V Ω : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable {G : Bonds E V} {J : E → ℝ} {p : ℕ} {a y : V}
variable {Φ : CJN.Jet V}

def visitMass (G : Bonds E V) (J : E → ℝ) (a y : V) (z : Fin p → V) : ℝ :=
  ∑ K : Set V, clusterMass G J a y K * (if ∀ i, z i ∈ K then 1 else 0)

def pathProduct (G : Bonds E V) (J : E → ℝ) (a y : V)
    (z : Fin p → V) (π : Equiv.Perm (Fin p)) : ℝ :=
  pathValue (fun x y => correlation G J (pair x y)) (List.ofFn fun i => z (π i)) a y

omit [Fintype V] in
theorem pathProduct_nonneg (hJ : ∀ e, 0 ≤ J e) (z : Fin p → V) (π : Equiv.Perm (Fin p)) :
    0 ≤ pathProduct G J a y z π :=
  path_nonneg (fun _ _ => correlation_nonneg G J _ hJ) _ _ _

def terminalLabels (p : ℕ) : Family (Label p) := insert (tag none) (labels p)

omit [Fintype V] in
/-- No lower estimate is assumed here. The terminal order is
selected solely from the connected pairing. -/
theorem circuit_order (hc : Inputs Φ (fun x y => correlation G J (pair x y)))
    {F : Family (Label p)}
    (c : Circuit (labels p) F (none,false) (none,true)) :
    ∃ π : Equiv.Perm (Fin p), ∀ z : Fin p → V,
      (∏ A ∈ F, block Φ (locate p a y (assign a z)) A) = pathProduct G J a y z π := by
  obtain ⟨u,hu,he,ht⟩ := c.walk hc
  obtain ⟨π,rfl⟩ := order_equiv u hu he
  refine ⟨π,fun z => ?_⟩
  have hp := locate_places p a y
  rw [ht _ _ (hp.marks (assign a z)),order_sites,hp.start,hp.finish]
  rfl

/-- Field estimate needed after applying the labelled lower bound,
including all repeated-site configurations. -/
def VisitLower (G : Bonds E V) (J : E → ℝ) (Φ : CJN.Jet V) (a y : V) : Prop :=
  ∀ zs : List V, (∑ K : Set V, clusterMass G J a y K *
    (if ∀ z ∈ zs, z ∈ K then (1:ℝ) else 0)) ≤ Φ (a :: y :: zs.flatMap (fun z => [z,z]))

theorem visitMass_le_block (hc : Inputs Φ (fun x y => correlation G J (pair x y)))
    (hl : VisitLower G J Φ a y) (z : Fin p → V) :
    visitMass G J a y z ≤
      block Φ (locate p a y (assign a z)) (legs (terminalLabels p)) := by
  have hi := hl ((labels p).toList.map (assign a z))
  have h := block_value hc.sym (locate_places p a y) (labels_match p)
    (by simp) (labels_fresh p) (assign a z)
  refine le_trans (le_of_eq ?_) (hi.trans_eq h.symm)
  exact sum_congr rfl fun K _ => congrArg (clusterMass G J a y K * ·)
    (if_congr (assign_support a z K).symm rfl rfl)

variable [Fintype Ω]

theorem many_visit_weighted (hJ : ∀ e, 0 ≤ J e) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (z : Ω → Fin p → V) (hc : Inputs Φ (fun x y => correlation G J (pair x y)))
    (hl : VisitLower G J Φ a y) :
    ∃ π : Equiv.Perm (Fin p), (∑ ω, w ω * visitMass G J a y (z ω)) ≤
      ((2*p+1).factorial : ℝ) * ∑ ω, w ω * pathProduct G J a y (z ω) π := by
  let costAt := fun π => ∑ ω, w ω * pathProduct G J a y (z ω) π
  obtain ⟨π,_,hπ⟩ := exists_max_image univ costAt univ_nonempty
  have hB : 0 ≤ costAt π :=
    sum_nonneg fun ω _ => mul_nonneg (hw ω) (pathProduct_nonneg hJ _ _)
  let f ω := block Φ (locate p a y (assign a (z ω)))
  have hf : ∀ ω, Rules (f ω) := fun _ => hc.rules _
  have hn : ((none,false) : Label p) ≠ (none,true) := by simp
  have he : EvenFamily (terminalLabels p) :=
    (labels_match p).even.insert (insert_nonempty _ _) (pair_even hn) (labels_fresh p)
  have hu : (legs (terminalLabels p)).Nonempty :=
    ⟨(none,false),by rw [terminalLabels,legs_insert]; simp [tag]⟩
  have hh : cost (legs (terminalLabels p)) = ((2*p+1).factorial : ℝ) := by
    simpa only [labels_card] using (labels_match p).initial_cost hn (labels_fresh p)
  refine ⟨π,?_⟩
  rw [← hh]
  have he' (F : Family (Label p)) (h : EvenFamily F)
      (hs : legs (terminalLabels p) = legs F) (ht : Connected (terminalLabels p) F)
      (hp : ∀ A ∈ F, A.card = 2) : CJN.Links.mass w f F ≤ costAt π := by
    have c : Circuit (labels p) F (none,false) (none,true) :=
      ⟨labels_match p,⟨h,hp⟩,hn,labels_fresh p,hs,ht⟩
    obtain ⟨σ,hσ⟩ := circuit_order (a := a) (y := y) hc c
    exact le_trans (le_of_eq (sum_congr rfl fun ω _ => congrArg (w ω * ·) (hσ (z ω))))
      (hπ σ (mem_univ σ))
  exact le_trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (visitMass_le_block hc hl (z ω)) (hw ω)) (one_block hw hf hB he hu he')

theorem many_visit (hJ : ∀ e, 0 ≤ J e) (z : Fin p → V)
    (hc : Inputs Φ (fun x y => correlation G J (pair x y)))
    (hl : VisitLower G J Φ a y) :
    ∃ π : Equiv.Perm (Fin p), visitMass G J a y z ≤
      ((2*p+1).factorial : ℝ) * pathProduct G J a y z π := by
  obtain ⟨π,hπ⟩ := many_visit_weighted hJ (fun _ : Unit => 1) (fun _ => zero_le_one)
    (fun _ => z) hc hl
  exact ⟨π,by simpa only [Fintype.sum_unique,one_mul] using hπ⟩

theorem many_visit_sum (hJ : ∀ e, 0 ≤ J e) (z : Fin p → V)
    (hc : Inputs Φ (fun x y => correlation G J (pair x y)))
    (hl : VisitLower G J Φ a y) :
    visitMass G J a y z ≤
      ((2*p+1).factorial : ℝ) * ∑ π : Equiv.Perm (Fin p), pathProduct G J a y z π := by
  obtain ⟨π,hπ⟩ := many_visit hJ z hc hl
  exact hπ.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (fun σ _ => pathProduct_nonneg hJ z σ) (mem_univ π)) (Nat.cast_nonneg _))

theorem many_visit_spatial (hJ : ∀ e, 0 ≤ J e) (w : Fin p → V → ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (hc : Inputs Φ (fun x y => correlation G J (pair x y)))
    (hl : VisitLower G J Φ a y) :
    ∃ π : Equiv.Perm (Fin p), (∑ z : Fin p → V, (∏ i, w i (z i)) * visitMass G J a y z) ≤
      ((2*p+1).factorial : ℝ) *
        ∑ z : Fin p → V, (∏ i, w i (z i)) * pathProduct G J a y z π :=
  many_visit_weighted hJ _ (fun z => prod_nonneg fun i _ => hw i (z i)) (fun z => z) hc hl

end
end IsingCurrent
