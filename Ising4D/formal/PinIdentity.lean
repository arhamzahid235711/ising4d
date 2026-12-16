import Ising4D.formal.SignedMark
import Ising4D.formal.MarkComparison

/-!
# Exact finite-volume mass of a pinned mark

Both pins are in the units of the infinite-volume, undepleted
correlation. Multiplying the two reference factors back recovers
the actual site mass without any ratio of finite-volume source
weights. The isolated-site diagonal vanishes because the second
root is distinct from the mark.
-/

namespace IsingLattice.Charges
noncomputable section

open IsingCurrent Price ConnectedHit Finset Ordered
open scoped Classical FreeEndpoint
attribute [local instance 2000] siteOrder

variable {S : Finset Site} {β ξ : ℝ} {R N : ℕ} {z a b : S}

def allEarlier (z : S) (P : Set S) : Set S := ↑(prior P.toFinset z)

def pinGlobal (β : ℝ) (z b : S) (P : Set S) : ℝ :=
  globalCost (spinGraph S) β z (allEarlier z P) (atPin β z b) (palmWeight S β)

theorem allEarlier_self (z : S) (P : Set S) : z ∉ allEarlier z P :=
  fun h => @lt_irrefl S (FreeEndpoint.lexOrder S).toPreorder z (mem_filter.mp h).2

theorem pin_positive {x : Site} (hξ : 0 < ξ) (ha : adequate β ξ x) : 0 < G β x := by
  have hu := hξ.trans_le ha
  exact pos_of_mul_pos_left hu (sq_nonneg _)

theorem pin_average (hβ : 0 ≤ β) (ha : G β (a.val-z.val) ≠ 0) (F : S → S → ℝ) :
    G β (z.val-a.val) * average (atPin β z a) (palmWeight S β) F =
      ∑ x, (chi β)⁻¹ * F a x := by
  rw [← neg_sub a.val z.val,G_neg hβ,average,sum_eq_single a]
  · rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [atPin,pin,if_true,palmWeight,one_div,← mul_assoc,mul_inv_cancel₀ ha,one_mul]
  · intro b _ hb
    simp [atPin,pin,hb]
  simp

theorem pinVisit_eq (hβ : 0 ≤ β) (ha : G β (a.val-z.val) ≠ 0) (P : Set S) :
    G β (z.val-a.val) * pinVisit β z a P =
      ∑ x, (chi β)⁻¹ * eventMass (spinGraph S) (fun _ => β) (pair z a) (pair z x)
        (fun n => cluster (spinGraph S) n z = P) :=
  pin_average hβ ha (fun y x => eventMass (spinGraph S) (fun _ => β) (pair z y) (pair z x)
    (fun n => cluster (spinGraph S) n z = P))

theorem pinGlobal_eq (hβ : 0 ≤ β) (hb : G β (b.val-z.val) ≠ 0) (hz : z ≠ b)
    (P : Set S) :
    G β (z.val-b.val) * pinGlobal β z b P =
    charge (row (remaining (spinGraph S) (fun _ => β)) (fun _ => (chi β)⁻¹) b) P.toFinset z := by
  have h := chargeexact (spinGraph S) β z (allEarlier z P) (atPin β z b) (palmWeight S β)
    hβ (allEarlier_self z P)
  have he : atPin β z b z = 0 := by simp [atPin,pin,hz]
  rw [he,zero_mul,add_zero] at h
  rw [pinGlobal,← h,mul_sub,pin_average hβ hb,pin_average hβ hb,charge,coe_insert]
  rfl

theorem siteMass_pin (hβ : 0 ≤ β) (hξ : 0 < ξ)
    (h : admissible β ξ a.val b.val R N z.val) :
    Endpoint.siteMass (spinGraph S) (fun _ => β) (chi β)⁻¹ a b z =
    poleWeight β a.val b.val z.val * integral (pinVisit β z a) (pinGlobal β z b) := by
  have ha := (pin_positive hξ h.1.2).ne'
  have hb := (pin_positive hξ h.2.2).ne'
  have hz : z ≠ b := fun he => eligible_ne h.2 (by rw [he,sub_self])
  rw [Endpoint.siteMass,poleWeight,integral,mul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [mul_mul_mul_comm,pinVisit_eq hβ ha,pinGlobal_eq hβ hb hz]

/-- Signed integrated deficit. Both the source graph and every hole are retained. -/
def pinDeficit (β : ℝ) (z a b : S) (d r : ℕ) : ℝ :=
  poleWeight β a.val b.val z.val *
    integral (pinVisit β z a) (fun P => pinLocal β z b d r P - pinGlobal β z b P)

theorem pinDeficit_eq (hβ : 0 ≤ β) (hξ : 0 < ξ)
    (h : admissible β ξ a.val b.val R N z.val) (d r : ℕ) :
    pinDeficit β z a b d r =
    poleWeight β a.val b.val z.val * integral (pinVisit β z a) (pinLocal β z b d r) -
      Endpoint.siteMass (spinGraph S) (fun _ => β) (chi β)⁻¹ a b z := by
  rw [siteMass_pin hβ hξ h,pinDeficit]
  simp only [integral,mul_sub,sum_sub_distrib]

end
end IsingLattice.Charges
