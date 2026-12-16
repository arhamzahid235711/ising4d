import Ising4D.formal.SignedPin
import Ising4D.formal.PinIncident

/-!
# The two ordered edge assignments with one pinned endpoint

In the second summand the disconnection detector is reversed before
applying the one-row comparison. This does not reverse the set of
earlier holes. The two costs are each bounded separately.
-/

namespace IsingLattice.Charges
noncomputable section

open IsingCurrent Price ConnectedHit Detector Finset MeasureTheory
open scoped Classical

variable {S : Finset Site} {β ε u : ℝ} {d m : ℕ} {x z : S} {F : Set S}

theorem ends_near (z : S) (e : bonds S) (he : incident (spinGraph S) {z} e) :
    radiusAt S z.val ((spinGraph S).left e) ≤ 1 ∧
      radiusAt S z.val ((spinGraph S).right e) ≤ 1 := by
  have ht : Height (spinGraph S) (radiusAt S z.val) := spinDistance_height S z
  have h0 : radiusAt S z.val z = 0 := by simp [radiusAt]
  have h := ht e
  rcases he with hx | hx
  · rw [show (spinGraph S).left e = z from hx,h0] at h ⊢
    exact ⟨Nat.zero_le _,h.2⟩
  rw [show (spinGraph S).right e = z from hx,h0] at h ⊢
  exact ⟨h.1,Nat.zero_le _⟩

theorem SignedPin.contact (g : SignedPin S β z.val x.val m ε) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (he : 0 ≤ ε) (hu : u ∈ Set.Icc 0 β)
    (hd : d ≤ m) (hm : 1 ≤ m) (hF : F ⊆ hitRegion S z.val m) (hx : x ∉ F)
    (hfree : ∀ e, ¬insideCut S z.val m e → incidentStrength β u z F e = β) :
    localContact (spinGraph S) β z F (palmWeight S β) (palmWeight S β) (radiusAt S z.val) d u ≤
    localContact (spinGraph S) β z F (atPin β z x) (palmWeight S β) (radiusAt S z.val) d u +
      16 * (ε + pinDebt β z x) := by
  let j := incidentStrength β u z F
  have hj : ∀ e, 0 ≤ j e := incidentStrength_nonneg hβ hu.1 z F
  have hub : ∀ e, j e ≤ β := incidentStrength_le hβ hu.2 z F
  have hfix {a : S} (ha : radiusAt S z.val a ≤ 1) (b : S) :=
    g.local hβ hs hj hub hfree hF (ha.trans hm) hx hd b
  let c := ε + pinDebt β z x
  have hc := add_nonneg he (pinDebt_nonneg hβ z x)
  have hv : (∑ e, speed (spinGraph S) z e) * (c+c) ≤ 16 * c :=
    (mul_le_mul_of_nonneg_right (speed_le z) (add_nonneg hc hc)).trans_eq (by ring)
  refine le_trans ?_ (add_le_add le_rfl hv)
  rw [localContact,localContact,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases hi : incident (spinGraph S) {z} e
  · have hn := ends_near z e hi
    have hl := hfix hn.1 ((spinGraph S).right e)
    have hr := hfix hn.2 ((spinGraph S).left e)
    rw [localJ_flip,localJ_flip _ _ _ _ (terminalWeight (atPin β z x) F _)] at hr
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (speed_nonneg z e)
    exact (add_le_add hl hr).trans_eq (add_add_add_comm _ _ _ _)
  simp only [speed,if_neg hi,zero_mul,zero_add,le_refl]

theorem SignedPin.cost (g : SignedPin S β z.val x.val m ε) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (he : 0 ≤ ε)
    (hd : d ≤ m) (hm : 1 ≤ m) (hF : F ⊆ hitRegion S z.val m) (hx : x ∉ F)
    (hfree : ∀ u ∈ Set.Icc 0 β, ∀ e, ¬insideCut S z.val m e → incidentStrength β u z F e = β) :
    localCost (spinGraph S) β z F (palmWeight S β) (palmWeight S β) (radiusAt S z.val) d ≤
    localCost (spinGraph S) β z F (atPin β z x) (palmWeight S β) (radiusAt S z.val) d +
      16 * β * (ε + pinDebt β z x) := by
  have h₁ := integrable_localContact (spinGraph S) β z F (palmWeight S β)
    (palmWeight S β) (radiusAt S z.val) d hβ
  have h₂ := integrable_localContact (spinGraph S) β z F (atPin β z x)
    (palmWeight S β) (radiusAt S z.val) d hβ
  have h₃ : IntervalIntegrable (fun _ => 16 * (ε + pinDebt β z x)) volume 0 β :=
    intervalIntegrable_const
  refine le_trans (intervalIntegral.integral_mono_on hβ h₁ (h₂.add h₃)
    (fun u hu => g.contact hβ hs he hu hd hm hF hx (hfree u hu))) ?_
  rw [intervalIntegral.integral_add h₂ h₃,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,localCost]
  exact le_of_eq (by ring)

end
end IsingLattice.Charges
