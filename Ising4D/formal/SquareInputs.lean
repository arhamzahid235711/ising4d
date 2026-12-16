import Ising4D.formal.SquareGeometry
import Ising4D.formal.PricePin

/-!
# From terminal comparisons to the finite marked-square hypotheses

All four laws start at the marked vertex. The local inverse uses
the star reference on a box of radius m. The exterior detector
starts at d, strictly beyond the gap comparison endpoint P.
-/

namespace IsingLattice.Charges

open IsingCurrent CurrentSwitch Price HitProduct HitSquare HitDetector Detector
open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {S : Finset Site} {β ξ I ε C : ℝ} {m P d D R N n : ℕ} {o x z : Site}

open Grid

def StarAt (S : Finset Site) (β : ℝ) (o : Site) (m P : ℕ) (ε : ℝ) : Prop :=
  ∀ v : S, v.val = o →
    ProductGap (spinGraph S) (fun _ => β) (fun _ => β) (fun _ => β) v v
      (palmWeight S β) (palmWeight S β) (palmWeight S β)
      (insideCut S o m) (outsideCut S o P) ε

theorem star_at (hβ : 0 ≤ β)
    (g : Comparison β o (fun _ => (chi β)⁻¹) m m P ε) :
    ∀ᶠ S : Finset Site in atTop, StarAt S β o m P ε := by
  filter_upwards [g] with S hS v hv
  have h : TwoEnds S o m P β (fun _ => β) (fun _ => β) (fun _ => β) ∅ ∅ :=
    ⟨⟨fun _ => hβ,le_rfl,le_rfl,le_rfl,le_rfl,fun _ _ => rfl,fun _ _ => rfl,
        Set.empty_subset _,Set.empty_subset _⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  have hr : radiusAt S o v ≤ m := by simp [radiusAt,hv]
  intro t ht F hf hF
  have hp := hS _ _ _ _ _ h v v hr hr t (fun _ => F) (fun _ => hf) ht
    (fun _ n l => (abs_of_nonneg (hF n l).1).trans_le (hF n l).2)
  rw [Set.empty_union] at hp
  have he : palmWeight S β =
      terminalWeight (fun _ => (chi β)⁻¹) (∅ : Set S) v := by
    funext x
    simp [terminalWeight,palmWeight,one_div]
  simp only [he,test_terminal]
  rw [add_comm]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans hp)

theorem mark_window_inside (v : S) (m : ℕ) (e : bonds S) (he : ¬ markWindow S v m e) :
    insideCut S v.val m e := not_lt.mp fun h => he (Or.inl h)

theorem pin_at (hβ : 0 ≤ β) (hξ : 0 < ξ) (v c : S)
    (hc : adequate β ξ (c.val-v.val))
    (h : PinAt S β v.val c.val m P ε) :
    Pinned (spinGraph S) (fun _ => β) v c (palmWeight S β)
      (markWindow S v m) (outsideCut S v.val P) (G β (v.val-c.val)) ε := by
  have h₁ : 0 < G β (c.val-v.val) := by
    by_contra! h₁
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h₁ (sq_nonneg _))) (hξ.trans_le hc)
  have h₂ : G β (v.val-c.val) = G β (c.val-v.val) := by rw [← neg_sub,G_neg hβ]
  refine ⟨h₁.trans_eq h₂.symm,
    spin_corr_le S _ β (fun _ => hβ) hβ (fun _ => le_rfl) c v,?_⟩
  have h₃ : ProductGap (spinGraph S) (fun _ => β) (fun _ => β) (fun _ => β) v v
      (pin c (G β (c.val-v.val))) (terminalWeight (palmWeight S β) ∅ v)
      (pin c (G β (c.val-v.val))) (insideCut S v.val m) (outsideCut S v.val P) ε :=
    @h v v c rfl rfl (by simp [radiusAt]) (fun _ => β) ∅
    (fun _ => hβ) (fun _ => le_rfl) (fun _ _ => rfl) (Set.empty_subset _) (by simp) (by simp)
  have h₄ : terminalWeight (palmWeight S β) ∅ v = palmWeight S β := by
    funext x
    simp [terminalWeight]
  rw [h₄] at h₃
  rw [h₂]
  intro t ht F hf hF
  exact ProductGap.restrict h₃ (mark_window_inside v m) (fun _ he => he) ht F hf hF

theorem site_input (hβ : 0 ≤ β) (hξ : 0 < ξ) (hir : InfraredMajorant β I)
    (hd : P < d) (hD : 2*d ≤ D) (c a v : S)
    (hv : admissible β ξ c.val a.val R N v.val)
    (h₁ : PinAt S β v.val c.val m P ε) (h₂ : PinAt S β v.val a.val m P ε)
    (h₃ : StarAt S β v.val m P ε) (hi : pairInverse (markRef S β v m) ≤ C) :
    AtMark (spinGraph S) (fun _ => β) (palmWeight S β) c a v (radiusAt S v.val) d D
      (G β (v.val-c.val)) (G β (v.val-a.val)) C (falseBudget I d D) ε := by
  refine ⟨radiusAt_height S _,by simp [radiusAt],false_bound hβ hir (by omega) hD v,
    markWindow S v m,outsideCut S v.val P,?_,pin_at hβ hξ v c hv.1.2 h₁,
    pin_at hβ hξ v a hv.2.2 h₂,?_,hi⟩
  swap
  · exact ProductGap.restrict (I := insideCut S v.val m) (O := outsideCut S v.val P)
      (@h₃ v rfl) (mark_window_inside v m) (fun _ he => he)
  intro e he
  exact hd.trans_le (not_lt.mp fun h => he (Or.inl h))

end
end IsingLattice.Charges
