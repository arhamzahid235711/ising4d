import Ising4D.formal.PinCharge
import Ising4D.formal.PinAssembly

/-!
# Exact normalization of the contact assigned to a mark

Every denominator is the free infinite-volume two-point function.
The prefix is formed from the full first cluster before any truncation.
At a retained leg the isolated term in the integrated charge is zero.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent Price ConnectedHit Detector Ordered Finset FreeEndpoint
open scoped Classical

variable {S : Finset Site} {β β₀ γ u B C ε ξ p : ℝ} {r d m M R N : ℕ} {z x y c b : S}

def pinMass (β : ℝ) (z c x : S) :=
  Price.remote (spinGraph S) (fun _ => β) z (atPin β z c) (atPin β z x) (fun _ => False)

def pinDebit (β : ℝ) (z b y : S) (P : Set S) :=
  charge (fun F => average (atPin β z b) (atPin β z y)
    (remaining (spinGraph S) (fun _ => β) F)) P.toFinset z

theorem average_atPin (β : ℝ) (z b y : S) (F : S → S → ℝ) :
    average (atPin β z b) (atPin β z y) F =
      (G β (b.val-z.val))⁻¹ * (G β (y.val-z.val))⁻¹ * F b y := by
  simp [average,atPin,pin,ite_mul,mul_ite]

theorem pinMass_eq (β : ℝ) (z c x : S) (P : Set S) :
    pinMass β z c x P =
      (G β (c.val-z.val))⁻¹ * (G β (x.val-z.val))⁻¹ *
      eventMass (spinGraph S) (fun _ => β) (pair z c) (pair z x)
        (fun n => cluster (spinGraph S) n z = P) :=
  average_atPin β z c x _

theorem pinDebit_eq (β : ℝ) (z b y : S) (P : Set S) :
    pinDebit β z b y P =
      (G β (b.val-z.val))⁻¹ * (G β (y.val-z.val))⁻¹ *
      charge (fun F => remaining (spinGraph S) (fun _ => β) F b y) P.toFinset z := by
  simp only [pinDebit,charge,average_atPin,mul_sub]

theorem pinMass_nonneg (hβ : 0 ≤ β) (z c x : S) (P : Set S) :
    0 ≤ pinMass β z c x P :=
  Price.remote_nonneg _ _ _ _ _ _ (fun _ => hβ) (atPin_nonneg hβ z c) (atPin_nonneg hβ z x) P

theorem pinMass_le (hβ : 0 ≤ β) (z c x : S) : (∑ P, pinMass β z c x P) ≤ 1 := by
  rw [pinMass,remote_mass]
  exact (mul_le_of_le_one_left (Simultaneous.amount_nonneg _ _ _ z ∅ (fun _ => hβ)
    (atPin_nonneg hβ z x)) (pin_amount_one hβ (fun _ => hβ) (fun _ => le_rfl) z c _ le_rfl)).trans
    (pin_amount_one hβ (fun _ => hβ) (fun _ => le_rfl) z x _ le_rfl)

theorem eligible_G_ne {a : Site} (hξ : 0 < ξ) (h : eligible β ξ R N a) :
    G β a ≠ 0 := by
  intro he
  have ht := hξ.trans_le h.2
  rw [he,zero_mul] at ht
  exact (lt_irrefl _) ht

theorem pin_contact (hβ : 0 ≤ β) (hξ : 0 < ξ)
    (hc : admissible β ξ c.val b.val R N z.val)
    (hx : eligible β ξ R N (x.val-z.val)) (hy : eligible β ξ R N (y.val-z.val)) :
    IsingCurrent.Endpoint.contact (spinGraph S) (fun _ => β) (chi β)⁻¹ c b z x y =
      integral (pinMass β z c x) (pinDebit β z b y) *
      poleWeight β c.val b.val z.val *
      (spinLaw β (x.val-z.val) * spinLaw β (y.val-z.val)) := by
  have h1 := eligible_G_ne hξ hc.1
  have h2 := eligible_G_ne hξ hc.2
  have h3 := eligible_G_ne hξ hx
  have h4 := eligible_G_ne hξ hy
  rw [IsingCurrent.Endpoint.contact,integral,poleWeight,← neg_sub c.val z.val,
    ← neg_sub b.val z.val,G_neg hβ,G_neg hβ,sum_mul,sum_mul,mul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [pinMass_eq,pinDebit_eq,spinLaw,spinLaw,div_eq_mul_inv,div_eq_mul_inv]
  generalize G β (c.val-z.val) = A at *
  generalize G β (b.val-z.val) = B at *
  generalize G β (x.val-z.val) = X at *
  generalize G β (y.val-z.val) = Y at *
  have he : A*A⁻¹*(B*B⁻¹)*(X*X⁻¹)*(Y*Y⁻¹) = 1 := by
    rw [mul_inv_cancel₀ h1,mul_inv_cancel₀ h2,mul_inv_cancel₀ h3,mul_inv_cancel₀ h4]
    norm_num
  conv_lhs =>
    rw [← one_mul ((chi β)⁻¹^2 * _),← he]
  ring

theorem LabelPrice.of_pins (hβ : 0 ≤ β) (hs : Summable (G β)) (hξ : 0 < ξ)
    (hc : admissible β ξ c.val b.val R N z.val)
    (hx : eligible β ξ R N (x.val-z.val)) (hy : eligible β ξ R N (y.val-z.val))
    (h : integral (pinMass β z c x) (pinDebit β z b y) ≤ p) :
    LabelPrice β p S c b z x y := by
  rw [LabelPrice,pin_contact hβ hξ hc hx hy]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (pole_nonneg hβ _ _ _))
    (mul_nonneg (spinLaw_nonneg hβ hs _) (spinLaw_nonneg hβ hs _))

theorem pinDebit_le (g : GapScale γ B C d r) (h₀ : 0 < β₀) (hb : β₀ ≤ β)
    (hbg : β ≤ γ) (hs : Summable (G β)) (he : 0 ≤ ε)
    (hr : r+1 ≤ m) (hb' : PinAt S β z.val b.val m M ε) (hy : PinAt S β z.val y.val m M ε)
    (hn : z ≠ b) (P : Set S) :
    pinDebit β z b y P ≤ localMark β S z d r P + chargePinError β β₀ B C ε d r := by
  let F := (↑(prior P.toFinset z) : Set S)
  have hz : z ∉ F := by
    intro h
    exact @lt_irrefl S (FreeEndpoint.lexOrder S).toPreorder z (mem_filter.mp h).2
  have hβ := h₀.le.trans hb
  have hh := charge_le_localCost (spinGraph S) β z F (atPin β z b) (atPin β z y)
    (radiusAt S z.val) d hβ hz (atPin_nonneg hβ z b) (atPin_nonneg hβ z y)
  rw [show atPin β z b z = 0 by simp [atPin,pin,hn],zero_mul,add_zero] at hh
  rw [pinDebit,charge,coe_insert]
  exact hh.trans (localCost_pins g h₀ hb hbg hs he hr hb' hy F)

end
end IsingLattice.Charges
