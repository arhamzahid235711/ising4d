import Ising4D.formal.CommonShift
import Ising4D.formal.LossWeight

/-!
# The four-leg majorant for a single lattice mark

The same common translation is removed from the two endpoint labels.
All discarded marks can be paid for by the two pole legs, without a
factor for the number of terminals or the shape of the free volume.
-/

namespace IsingLattice.Charges
noncomputable section

open FreeEndpoint IsingCurrent IsingCurrent.Endpoint Finset
open scoped Classical

variable {β : ℝ} {S : Finset Site} {f : Site → ℝ}

theorem leg_at (hβ : 0 ≤ β) (c z : S) :
    correlation (spinGraph S) (fun _ => β) (pair z c) ≤ G β (z.val-c.val) := by
  rw [← finiteCorr_embed_pair,IsingCurrent.pair_comm]
  exact finiteCorr_pair_le S hβ le_rfl _ _

theorem pole_at (hβ : 0 ≤ β) (c d z : S) :
    pole (spinGraph S) (fun _ => β) 1 c d z ≤ poleWeight β c.val d.val z.val := by
  rw [pole,one_mul,IsingCurrent.pair_comm d z]
  exact mul_le_mul (leg_at hβ c z) (leg_at hβ d z)
    (correlation_nonneg _ _ _ (fun _ => hβ)) (G_nonneg hβ _)

theorem legs_at (hβ : 0 ≤ β) (hs : Summable (G β)) (c d z x y : S) :
    fourLegs (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z x y ≤
      poleWeight β c.val d.val z.val *
        (spinLaw β (x.val-z.val) * spinLaw β (y.val-z.val)) := by
  have h := legs_le (spinGraph S) (fun _ => β) (embedSites S) c d z x y (fun _ => hβ)
    (inv_nonneg.mpr (chi_pos hβ hs).le) zero_le_one (leg_bound hβ hs S)
  rw [one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pole_at hβ c d z)
    (mul_nonneg (spinLaw_nonneg hβ hs _) (spinLaw_nonneg hβ hs _)))

theorem contact_at (hβ : 0 ≤ β) (hs : Summable (G β)) (c d z x y : S) :
    0 ≤ contact (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z x y ∧
    contact (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z x y ≤
      poleWeight β c.val d.val z.val *
        (spinLaw β (x.val-z.val) * spinLaw β (y.val-z.val)) := by
  have h := contact_bounds (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z x y (fun _ => hβ)
  exact ⟨h.1,h.2.trans (legs_at hβ hs c d z x y)⟩

theorem atMark_ref (hβ : 0 ≤ β) (hs : Summable (G β)) (c d z : S)
    (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1) :
    atMark β S c d z f ≤ poleWeight β c.val d.val z.val * ref β f := by
  have h := common_shift (embedSites S) z (spinLaw_mass hβ hs) (spinLaw_nonneg hβ hs) h0 h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (pole_nonneg hβ c.val d.val z.val))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (contact_at hβ hs c d z x y).2 (h0 _)

theorem atMark_pole (hβ : 0 ≤ β) (hs : Summable (G β)) (c d z : S)
    (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1) :
    atMark β S c d z f ≤ poleWeight β c.val d.val z.val :=
  (atMark_ref hβ hs c d z h0 h1).trans
    (mul_le_of_le_one_right (pole_nonneg hβ _ _ _) (ref_mem hβ hs f h0 h1).2)

end
end IsingLattice.Charges
