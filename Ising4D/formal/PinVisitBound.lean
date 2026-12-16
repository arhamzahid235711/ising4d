import Ising4D.formal.PinVisitLeg
import Ising4D.formal.SquareInputs

/-!
# A finite pinned visit with explicit exceptional mass

The exterior threshold applies only to the displaced fixed endpoint.
Even if that endpoint fails the threshold the star contribution still
carries the full local inverse gain.
-/

namespace IsingLattice.Charges

noncomputable section
open IsingCurrent CurrentSwitch Finset Filter Ordered Price Detector ConnectedHit HitProduct
open scoped Classical Topology

variable {S : Finset Site} {β C ξ η ε : ℝ} {z a v : S} {m r M N : ℕ}

variable {L R : ℕ}

/-- Product term from the two distinct single-current hit events. -/
def pinNoise (β : ℝ) (z a v : S) (m : ℕ) :=
  2 * hitLeg (spinGraph S) (fun _ => β) (hitRegion S v.val m) z (atPin β z a) *
    hitLeg (spinGraph S) (fun _ => β) (hitRegion S v.val m) z (palmWeight S β)

/-- Tested before division by the event of visiting v. -/
def pinReciprocal (β : ℝ) (z a v : S) (m : ℕ) :=
  integral (pinVisit β z a) (fun P =>
    if v ∈ P then singleInverse (markRef S β v m) (P ∩ hitRegion S v.val m) else 0)

theorem visit_pinned (hβ : 0 ≤ β) (hη : 0 < η) (hm : m ≤ L) (a v : S)
    (ha : adequate β η (v.val-a.val)) (h : PinAt S β v.val a.val L M ε) :
    Pinned (spinGraph S) (fun _ => β) v a (palmWeight S β)
      (markWindow S v m) (outsideCut S v.val M) (G β (v.val-a.val)) ε := by
  have k := pin_at hβ hη v a ((adequate_turn (a:=a.val) hβ v.val).mp ha) h
  refine ⟨k.pos,k.full,?_⟩
  intro t ht F hf hF
  exact ProductGap.restrict k.gap (fun e he h' => he (by
    unfold markWindow above at h' ⊢
    exact h'.imp (lt_of_le_of_lt hm) (lt_of_le_of_lt hm))) (fun _ he => he) ht F hf hF

theorem pinVisit_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (hε : 0 ≤ ε)
    (hη : 0 < η) (hm : m ≤ L) (z a v : S) (hz : z.val = 0)
    (hv : adequate β η v.val)
    (hp : PinAt S β v.val z.val L M ε)
    (hq : eligible β η R N (v.val-a.val) → PinAt S β v.val a.val L M ε) :
    let ν := markRef S β v m
    pinReciprocal β z a v m ≤
      G β v.val * (pairInverse ν + ε +
        if eligible β η R N (v.val-a.val) then
          G β (v.val-a.val)/G β a.val * (pairInverse ν + 2*ε)
        else G β (v.val-a.val)/G β a.val) + pinNoise β z a v m := by
  have hJ : ∀ _ : bonds S, 0 ≤ β := fun _ => hβ
  have hh := atPin_nonneg hβ z a
  have hk := weight_nonneg_palm (S:=S) hβ hs
  have h₁ := mixed_inverse (spinGraph S) (fun _ => β) z v (atPin β z a) (palmWeight S β)
    (radiusAt S v.val) m (by simp [radiusAt]) hJ hh hk
    (pin_amount_one hβ hJ (fun _ => le_rfl) z a _ le_rfl) (palm_row_le S hβ hs z)
    (palm_row_le S hβ hs v)
  have h₂ := visit_pinned hβ hη hm z v (by simpa only [hz,sub_zero]) hp
  have h₃ : correlation (spinGraph S) (fun _ => β) (pair v a) ≤ G β (v.val-a.val) := by
    rw [IsingCurrent.pair_comm]
    exact spin_corr_le _ _ _ hJ hβ (fun _ => le_rfl) _ _
  have hu : Row (spinGraph S) (fun _ => β) v (palmWeight S β) :=
    ⟨hJ,hk,palm_row_le S hβ hs v⟩
  have h₄ := mixed_pin_bound hu z a h₂ hε (G_nonneg hβ (a.val-z.val)) h₃
    (eligible β η R N (v.val-a.val))
    (fun hb => visit_pinned hβ hη hm a v hb.2 (hq hb))
  refine h₁.trans ((add_le_add h₄ le_rfl).trans_eq ?_)
  simp only [hz,sub_zero]
  rfl

end
end IsingLattice.Charges
