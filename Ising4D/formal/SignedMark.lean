import Ising4D.formal.SignedContact
import Ising4D.formal.PinRestore

/-!
# Lower comparison before the two remote losses

First restore the pin of the component that supplies the earlier
holes. For every outcome apply the signed disconnection comparison
to the truncated graph. These two steps retain the actual price law
at the marked point. They do not compare its local disconnection to
the global one or permit additional remote holes.
-/

namespace IsingLattice.Charges
noncomputable section

open IsingCurrent Price ConnectedHit Detector Finset Ordered
open scoped Classical FreeEndpoint
attribute [local instance 2000] siteOrder

variable {S : Finset Site} {β γ B I K ε ξ : ℝ} {r d m M R N : ℕ} {z a b : S}

def pinVisit (β : ℝ) (z a : S) : Set S → ℝ :=
  Price.remote (spinGraph S) (fun _ => β) z (atPin β z a) (palmWeight S β) (fun _ => False)

def pinLocal (β : ℝ) (z b : S) (d r : ℕ) (P : Set S) : ℝ :=
  localCost (spinGraph S) β z (beforeMark S z r P) (atPin β z b)
    (palmWeight S β) (radiusAt S z.val) d

theorem pinVisit_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (z a : S) (P : Set S) :
    0 ≤ pinVisit β z a P :=
  Price.remote_nonneg _ _ _ _ _ _ (fun _ => hβ) (atPin_nonneg hβ z a)
    (weight_nonneg_palm hβ hs) P

theorem pinVisit_mass (hβ : 0 ≤ β) (hs : Summable (G β)) (z a : S) :
    ∑ P, pinVisit β z a P ≤ 1 := by
  rw [pinVisit,remote_mass]
  exact (mul_le_of_le_one_right (Simultaneous.amount_nonneg _ _ _ _ ∅
    (fun _ => hβ) (atPin_nonneg hβ z a)) (palm_row_le S hβ hs z)).trans
      (pin_amount_one hβ (fun _ => hβ) (fun _ => le_rfl) z a _ le_rfl)

theorem pin_first (hβ : 0 < β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hε : 0 ≤ ε) (hξ : 0 < ξ) (hh : PathScales γ B I K r m)
    (hbg : β ≤ γ) (hrm : r ≤ m) (hfar : 4*m ≤ R)
    (hp : PinAt S β z.val a.val m M ε) (ha : eligible β ξ R N (a.val-z.val)) (d : ℕ) :
    markPrice β S z d r ≤ integral (pinVisit β z a) (localMark β S z d r) +
      16 * β * (pinError I ξ K ε r m + pinDebt β z a) := by
  have hc : 0 < 16 * β := by positivity
  let f := localMark β S z d r
  have hf (P) : 0 ≤ f P / (16 * β) ∧ f P / (16 * β) ≤ 1 := by
    have hb := localMark_bounds hβ.le hs z d r P
    exact ⟨div_nonneg hb.1 hc.le,(div_le_one hc).mpr hb.2⟩
  have hl : ReadsNear (radiusAt S z.val) r (fun P => f P / (16 * β)) :=
    fun P Q h => congrArg (fun x => x / (16 * β)) (localMark_reads β z d r P Q h)
  have h := transfer_one_pin hβ.le hs hir hε hξ hh hbg hrm hfar hp ha _ hf hl
  have he (μ : Set S → ℝ) : integral μ (fun P => f P / (16 * β)) = integral μ f / (16 * β) := by
    simp only [integral,sum_div,mul_div_assoc]
  rw [he,he,div_le_iff₀ hc,add_mul,div_mul_cancel₀ _ hc.ne',mul_comm _ (16*β)] at h
  exact h

theorem SignedPin.mark (g : SignedPin S β z.val b.val m ε) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (he : 0 ≤ ε) (hd : d ≤ m) (hr : r+1 ≤ m)
    (hb : m < radiusAt S z.val b) (P : Set S) :
    localMark β S z d r P ≤ pinLocal β z b d r P + 16 * β * (ε + pinDebt β z b) := by
  let F : Set S := ↑(prior P.toFinset z)
  have hf : beforeMark S z r P = cutHoles z F r := rfl
  unfold localMark pinLocal
  rw [hf]
  have hF := cutHoles_inside z F (show r ≤ m by omega)
  exact g.cost hβ hs he hd (by omega) hF (fun ht => (not_le.mpr hb) (hF ht))
    (fun u _ => incidentStrength_free β u z F hr)

theorem pin_second (hβ : 0 ≤ β) (hs : Summable (G β)) (he : 0 ≤ ε)
    (g : SignedPin S β z.val b.val m ε) (hd : d ≤ m) (hr : r+1 ≤ m)
    (hfar : m ≤ R) (hb : eligible β ξ R N (b.val-z.val)) (a : S) :
    integral (pinVisit β z a) (localMark β S z d r) ≤
      integral (pinVisit β z a) (pinLocal β z b d r) + 16 * β * (ε + pinDebt β z b) := by
  have hm : m < radiusAt S z.val b :=
    lt_of_le_of_lt hfar (lt_of_not_ge ((mem_sdiff.mp hb.1).2 ∘ maxRadius_le.mp))
  have hc : 0 ≤ 16 * β * (ε + pinDebt β z b) :=
    mul_nonneg (by positivity) (add_nonneg he (pinDebt_nonneg hβ z b))
  refine le_trans ?_ (add_le_add le_rfl (mul_le_of_le_one_left hc (pinVisit_mass hβ hs z a)))
  rw [integral,integral,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (g.mark hβ hs he hd hr hm P) (pinVisit_nonneg hβ hs z a P)

theorem pin_lower (hβ : 0 < β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hε : 0 ≤ ε) (hξ : 0 < ξ) (hh : PathScales γ B I K r m)
    (hbg : β ≤ γ) (hd : d ≤ m) (hr : r+1 ≤ m) (hfar : 4*m ≤ R)
    (hp : PinAt S β z.val a.val m M ε) (hq : SignedPin S β z.val b.val m ε)
    (ha : eligible β ξ R N (a.val-z.val)) (hb : eligible β ξ R N (b.val-z.val)) :
    markPrice β S z d r ≤ integral (pinVisit β z a) (pinLocal β z b d r) +
      16 * β * (pinError I ξ K ε r m + ε + pinDebt β z a + pinDebt β z b) := by
  have h₁ := pin_first hβ hs hir hε hξ hh hbg (show r ≤ m by omega) hfar hp ha d
  have h₂ := pin_second hβ.le hs hε hq hd hr (show m ≤ R by omega) hb a
  exact h₁.trans ((add_le_add h₂ le_rfl).trans_eq (by ring))

end
end IsingLattice.Charges
