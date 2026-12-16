import Ising4D.formal.ChargeRestore
import Ising4D.formal.PricePin

/-!
# Holding one deterministic arm at a lattice mark

The normalizer belongs to the mark even when a derivative moves the
start of a leg to a neighbour. At the mark the bound is one. At its
neighbour a fixed Griffiths factor suffices. Complete deletion of
either endpoint gives a zero row.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent Price ConnectedHit Detector
open scoped Classical

variable {S : Finset Site} {β β₀ ε : ℝ} {m M : ℕ} {a x z : S} {T : Set S}
  {j : bonds S → ℝ}

def atPin (β : ℝ) (z x : S) := pin x (G β (x.val-z.val))

theorem atPin_nonneg (hβ : 0 ≤ β) (z x y : S) : 0 ≤ atPin β z x y := by
  unfold atPin pin
  split
  · exact inv_nonneg.mpr (G_nonneg hβ _)
  · exact le_rfl

theorem pin_amount_le (hβ : 0 ≤ β) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (z x a : S) (h : S → ℝ) (hle : h ≤ atPin β z x) :
    amount (spinGraph S) j h a ∅ ≤ G β (x.val-a.val) / G β (x.val-z.val) := by
  calc
    _ ≤ ∑ y : S, atPin β z x y * correlation (spinGraph S) j (pair a y) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [remaining_empty]
      exact mul_le_mul_of_nonneg_right (hle y) (correlation_nonneg _ _ _ hj)
    _ = correlation (spinGraph S) j (pair a x) / G β (x.val-z.val) := by
      simp [atPin,pin,ite_mul,inv_mul_eq_div]
    _ ≤ _ := div_le_div_of_nonneg_right (spin_corr_le S j β hj hβ hub a x) (G_nonneg hβ _)

theorem pin_amount_one (hβ : 0 ≤ β) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (z x : S) (h : S → ℝ) (hle : h ≤ atPin β z x) :
    amount (spinGraph S) j h z ∅ ≤ 1 :=
  (pin_amount_le hβ hj hub z x z h hle).trans (div_self_le_one _)

theorem pin_amount_near (h₀ : 0 < β₀) (hb : β₀ ≤ β) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ β) (z x a : S) (ha : l1 (a.val-z.val) ≤ 1)
    (h : S → ℝ) (hle : h ≤ atPin β z x) :
    amount (spinGraph S) j h a ∅ ≤ rootCost β₀ := by
  have hβ := h₀.trans_le hb
  refine (pin_amount_le hβ.le hj hub z x a h hle).trans (le_trans ?_ (root_cost h₀ hb ha))
  have hp := near_pos hβ ha
  rw [← one_div,le_div_iff₀ hp,div_mul_eq_mul_div]
  have ht := G_chain hβ.le (a.val-z.val) (x.val-z.val)
  rw [sub_sub_sub_cancel_right,mul_comm] at ht
  exact (div_le_div_of_nonneg_right ht (G_nonneg hβ.le _)).trans (div_self_le_one _)

theorem mask_le {h : S → ℝ} (hh : ∀ v, 0 ≤ h v) (T : Set S) (a : S) :
    terminalWeight h T a ≤ h := by
  intro v
  unfold terminalWeight
  split
  · exact hh v
  · exact le_rfl

theorem pin_held (hβ : 0 ≤ β) (hs : Summable (G β)) (he : 0 ≤ ε)
    (h : PinAt S β z.val x.val m M ε)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hf : ∀ e, ¬insideCut S z.val m e → j e = β)
    (ha : radiusAt S z.val a ≤ m) (ht : T ⊆ hitRegion S z.val m) :
    Held (spinGraph S) j j a (terminalWeight (atPin β z x) T a)
      (terminalWeight (palmWeight S β) T a) (insideCut S z.val m) ε := by
  have hh := terminalWeight_nonneg (weight_nonneg_palm (S := S) hβ hs) T a
  intro t ht₀ F ho hb
  by_cases hdel : a ∈ T ∨ x ∈ T
  · have hzero : terminalWeight (atPin β z x) T a = 0 := by
      funext y
      by_cases hy : y = x
      · subst y
        simp [terminalWeight,hdel]
      simp [terminalWeight,atPin,pin,hy]
    rw [hzero]
    exact Held.zero hj hh he ht₀ F ho hb
  obtain ⟨ha',hx⟩ := not_or.mp hdel
  have heq : terminalWeight (atPin β z x) T a = atPin β z x := by
    funext y
    by_cases hy : y = x
    · subst y
      simp [terminalWeight,ha',hx]
    simp [terminalWeight,atPin,pin,hy]
  rw [heq]
  exact Held.product (h a z x rfl rfl ha j T hj hub hf ht ha' hx) hj hh
    (pin_amount_one hβ (fun _ => hβ) (fun _ => le_rfl) z x _ le_rfl) ht₀ F ho hb

theorem pin_held_full (hβ : 0 ≤ β) (hs : Summable (G β)) (he : 0 ≤ ε)
    (h : PinAt S β z.val x.val m M ε) :
    Held (spinGraph S) (fun _ => β) (fun _ => β) z (atPin β z x)
      (palmWeight S β) (insideCut S z.val m) ε := by
  have hempty (h : S → ℝ) : terminalWeight h ∅ z = h := by funext v; simp [terminalWeight]
  intro t ht F ho hf
  simpa only [hempty] using pin_held (j := fun _ => β) (a := z) hβ hs he h (fun _ => hβ) (fun _ => le_rfl)
      (fun _ _ => rfl) (by simp [radiusAt]) (Set.empty_subset _) ht F ho hf

end
end IsingLattice.Charges
