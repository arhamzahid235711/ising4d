import Ising4D.formal.RemovalRow
import Ising4D.formal.PinFrame
import Ising4D.formal.ObstacleKernel

/-!
# Relative cost of one omitted site at a pinned incident bond

The first factor is a near disconnection on the less depleted graph.
It remains inside the price, multiplied by a reciprocal intersection
with the actual local part of the set that supplied the hole. An
arbitrary choice of the pinned side is allowed.
-/

namespace IsingLattice.Charges.Removal

noncomputable section
open IsingCurrent Price ConnectedHit Ordered Narrow Shifted
open scoped Classical

variable {S : Finset Site} {γ u β B C K J ε H η : ℝ}
  {r s M m N R l D W d r' p A L : ℕ}
  {z x a b v : S} {F : Set S}

def charge (γ u : ℝ) (z a b x : S) (pinned : Bool) (F U : Set S) (v : S) :=
  sideAt (spinGraph S) (incidentStrength γ u z F) a b
    (terminalWeight (terminal γ z x pinned) F a)
    (terminalWeight (terminal γ z x (!pinned)) F b) U v

theorem charge_raw (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hu : u ∈ Set.Icc 0 γ)
    (hz : z.val = 0) (hb : maxRadius b.val ≤ L) (hη : η ≤ 1)
    (hx : UniformTerminal γ 0 L (fixedWeight γ 0 x.val) H η)
    (a v : S) (pinned : Bool) (F U : Set S) :
    charge γ u z a b x pinned F U v ≤ 2 * endLeg γ pinned x.val a.val v.val := by
  have hj := incidentStrength_nonneg hγ hu.1 z F
  have hub := incidentStrength_le hγ hu.2 z F
  have hh := terminalWeight_nonneg (terminal_nonneg hγ hs z x pinned) F a
  have hk := terminalWeight_nonneg (terminal_nonneg hγ hs z x (!pinned)) F b
  have ht := terminal_legs hγ hs hj hub hz a v x F pinned
  rw [mul_comm 2]
  exact (sideAt_raw _ _ _ _ _ _ _ _ hj hh hk).trans
    (mul_le_mul ht (terminal_cap hγ hs hj hub hz hη hx hb F (!pinned))
      (Simultaneous.amount_nonneg _ _ _ _ _ hj hk)
      ((legs_nonneg _ _ _ _ _ hj hh).trans ht))

theorem outer_clear (hz : z.val = 0) (hF : F ⊆ hitRegion S z.val r)
    (hv : r+N < maxRadius v.val) : ¬pinObstacle F v.val N := by
  rintro ⟨w,hw,hnear⟩
  have hh : radiusAt S z.val w ≤ r := hF hw
  rw [radiusAt,hz,sub_zero] at hh
  have h := maxRadius_triangle 0 w.val v.val
  rw [sub_zero,sub_zero,maxRadius_symm v.val w.val] at h
  exact (not_le.mpr hv) (h.trans (Nat.add_le_add hh hnear))

theorem charge_keep (g : ExtensionFrame β γ B C K s M m N R l D W d r' r p A L)
    (q : RootBound γ J) (hs : Summable (G γ)) (hu : u ∈ Set.Icc 0 γ) (hz : z.val = 0)
    (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1) (hε : 0 ≤ ε) (hη : η ≤ 1)
    (hx : UniformTerminal γ 0 L (fixedWeight γ 0 x.val) H η)
    (hp : PinAt S γ z.val x.val p A ε) (hr : R ≤ r)
    (hF : F ⊆ hitRegion S z.val r)
    (pinned : Bool) (hv : r+N < maxRadius v.val) (qa : LegAt S γ a v p A m ε)
    (qx : pinned = true → ReverseAt S γ x v m ε)
    (U Q : Set S) (hvQ : v ∈ Q) (hQ : Q ⊆ U) :
    charge γ u z a b x pinned F U v ≤
      J * pinKernel γ x.val v.val *
        (earlyPinPrice γ u z a b F r' d * singleInverse (markRef S γ v m) Q +
          (firstBound B C ε s M m N R + ε)) := by
  have hγ := g.scale.lower
  have hs' : s ≤ r' := by have := g.agree; have := g.scale.origin.lt; omega
  have ht : 2*M ≤ L := by
    have := g.scale.distant
    have := g.room
    have := g.detector
    have := g.inside
    omega
  have hw := PalmRule.full S hγ hs
  have he := (nearby_bounds hγ hs hu z (cutHoles z F r') a b d).1
  have hν : 0 ≤ singleInverse (markRef S γ v m) Q :=
    singleInverse_nonneg (Price.remote_nonneg _ _ _ _ _ _ (fun _ => hγ) hw.nonneg hw.nonneg) Q
  have ht' := add_nonneg (mul_nonneg he hν) (add_nonneg (g.scale.first_nonneg hε) hε)
  have hh := terminalWeight_nonneg (terminal_nonneg hγ hs z x pinned) F a
  have hk := terminalWeight_nonneg (terminal_nonneg hγ hs z x (!pinned)) F b
  by_cases hdel : a ∈ F
  · refine (sideAt_raw _ _ _ _ _ _ _ _ (incidentStrength_nonneg hγ hu.1 z F) hh hk).trans
      (le_trans (b:=0) ?_ (mul_nonneg (mul_nonneg q.pos.le (pinKernel_nonneg hγ _ _)) ht'))
    simp [legs,amount,row,terminalWeight,hdel]
  have hsite := markSite_cut (R:=R) (M:=M) hγ hu hz (show F ⊆ F from Set.Subset.rfl) g.agree
    (v:=v) (by unfold spinRadius; omega) (by unfold spinRadius; omega) (outer_clear hz hF hv)
  have hleg := terminal_mark hγ hs hz hη hx ht a F pinned qx
  have hap : spinRadius S a ≤ s := (maxRadius_le_l1 _).trans (ha.trans g.scale.origin.small.pos)
  have hpay := hleg.side g.scale hs hε hε hk (hw.mask (cutHoles z F r') a)
    (hw.mask (cutHoles z F r') b) hap g.small hsite qa.reverse
    (qa.forward.earlier (rootMask_cut hγ hu hz ha hdel g.mask) g.leg g.window qa.far) U Q hvQ hQ
    (fun D hD => opposite hγ hs hu hz hb hε hp (by have := g.mask; omega)
      hs' F D hD (!pinned))
  have heq : radiusAt S z.val = spinRadius S := by funext w; simp [radiusAt,hz,spinRadius]
  rw [← heq] at hpay
  refine hpay.trans (mul_le_mul_of_nonneg_right ?_ ht')
  have hc : cost γ x.val v.val pinned ≤ ratioCost γ x.val v.val := by
    cases pinned
    · exact one_le_two.trans (ratioCost_ge hγ _ _)
    exact le_rfl
  exact (mul_le_mul (q.upper ha v.val) hc hleg.out.price
    (mul_nonneg q.pos.le (G_nonneg hγ _))).trans_eq (mul_assoc _ _ _)

end
end IsingLattice.Charges.Removal
