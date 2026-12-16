import Ising4D.formal.PinFringe
import Ising4D.formal.UniversalKeep

/-!
# The opposite arm when a previously omitted hole is marked

A fixed pin can lie on either of the two incident rows. When it
lies on the unmarked arm we compare after the random near deletion,
keeping both terminal masks and the normalization at the origin.
Discarded marks pay the original two legs with their actual ratio.
-/

namespace IsingLattice.Charges.Removal

noncomputable section
open IsingCurrent Price ConnectedHit Ordered Narrow Shifted Thermal.Physical
open scoped Classical

variable {S : Finset Site} {γ u ε H η : ℝ} {r s p A L M m : ℕ}
  {z x a b v : S} {F : Set S} {j : bonds S → ℝ}

def terminal (γ : ℝ) (z x : S) (pinned : Bool) : S → ℝ :=
  if pinned then atPin γ z x else palmWeight S γ

def cost (γ : ℝ) (x v : Site) (pinned : Bool) : ℝ :=
  if pinned then ratioCost γ x v else 1

theorem terminal_nonneg (hγ : 0 ≤ γ) (hs : Summable (G γ)) (z x : S) (pinned : Bool) :
    ∀ y, 0 ≤ terminal γ z x pinned y := by
  cases pinned
  · exact weight_nonneg_palm hγ hs
  exact atPin_nonneg hγ z x

theorem terminal_union (z b : S) (γ u : ℝ) (h : S → ℝ) (F D : Set S) :
    amount (spinGraph S) (incidentStrength γ u z F) (terminalWeight h F b) b D =
      amount (spinGraph S) (incidentPath (spinGraph S) γ z u) h b (F ∪ D) := by
  rw [← amount_mask _ _ _ b D,← amount_mask _ _ _ b (F ∪ D),incidentStrength,
    eraseSites_twice,IsingLattice.weight_union]

theorem opposite (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hu : u ∈ Set.Icc 0 γ)
    (hz : z.val = 0) (hb : l1 b.val ≤ 1) (hε : 0 ≤ ε)
    (hp : PinAt S γ z.val x.val p A ε) (hr : r+1 ≤ p) (hsp : s ≤ r)
    (F D : Set S) (hd : D ⊆ {w | spinRadius S w ≤ s}) (pinned : Bool) :
    amount (spinGraph S) (incidentStrength γ u z F)
      (terminalWeight (terminal γ z x pinned) F b) b D ≤
    amount (spinGraph S) (incidentStrength γ u z (cutHoles z F r))
      (terminalWeight (palmWeight S γ) (cutHoles z F r) b) b D + ε := by
  rw [terminal_union,terminal_union]
  have hh := terminal_nonneg hγ hs z x pinned
  refine (row_antitone (spinGraph S) (incidentPath (spinGraph S) γ z u) _ b
    (incidentPath_nonneg _ _ _ hγ hu.1) hh
    (Set.union_subset_union_left D (show cutHoles z F r ⊆ F from Set.inter_subset_left))).trans ?_
  cases pinned
  · exact le_add_of_nonneg_right hε
  let X := cutHoles z F r ∪ D
  have hX : X ⊆ hitRegion S z.val r := by
    rintro w (hw|hw)
    · exact hw.2
    change radiusAt S z.val w ≤ r
    rw [hz,radiusAt,sub_zero]
    exact (show spinRadius S w ≤ s from hd hw).trans hsp
  have hcut : cutHoles z X r = X := Set.inter_eq_self_of_subset_left hX
  have hff := incidentStrength_free γ u z X hr
  rw [hcut] at hff
  have hnear : radiusAt S z.val b ≤ p := by
    rw [hz,radiusAt,sub_zero]
    exact (maxRadius_le_l1 _).trans (hb.trans (by omega))
  have he := pin_held hγ hs hε hp (incidentStrength_nonneg hγ hu.1 z X)
    (incidentStrength_le hγ hu.2 z X) hff hnear (T:=X)
    (fun w hw => (show radiusAt S z.val w ≤ r from hX hw).trans (by omega))
    zero_le_one (fun _ => (1:ℝ)) (fun _ _ _ => rfl) (fun _ => ⟨zero_le_one,le_rfl⟩)
  simpa only [test_const,mul_one,one_mul,incidentStrength,amount_mask] using he

theorem terminal_cap (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ γ) (hz : z.val = 0) (hη : η ≤ 1)
    (hx : UniformTerminal γ 0 L (fixedWeight γ 0 x.val) H η)
    (hb : maxRadius b.val ≤ L) (F : Set S) (pinned : Bool) :
    amount (spinGraph S) j (terminalWeight (terminal γ z x pinned) F b) b ∅ ≤ 2 := by
  cases pinned
  · exact (weight_cap_palm hγ hs j hj hub b _ (mask_le (weight_nonneg_palm hγ hs) F b)).trans
      one_le_two
  have he := pin_amount_le hγ hj hub z x b _ (mask_le (atPin_nonneg hγ z x) F b)
  rw [hz,sub_zero,← neg_sub b.val x.val,G_neg hγ] at he
  exact he.trans (pin_row_two hγ hη hx b.val hb)

theorem terminal_legs (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ γ) (hz : z.val = 0) (a v x : S) (F : Set S) (pinned : Bool) :
    legs (spinGraph S) j a v (terminalWeight (terminal γ z x pinned) F a) ≤
      endLeg γ pinned x.val a.val v.val := by
  cases pinned
  · simpa only [endLeg,Bool.false_eq_true,if_false,mul_one] using
      weighted_legs hγ hs j hj hub a v _ (mask_le (weight_nonneg_palm hγ hs) F a)
  have he := pin_amount_le hγ hj hub z x v _ (mask_le (atPin_nonneg hγ z x) F a)
  rw [hz,sub_zero,← neg_sub v.val x.val,G_neg hγ] at he
  exact mul_le_mul (spin_corr_le S j γ hj hγ hub a v) he
    (Simultaneous.amount_nonneg _ _ _ _ _ hj (terminalWeight_nonneg (atPin_nonneg hγ z x) F a))
    (G_nonneg hγ _)

theorem terminal_mark (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hz : z.val = 0)
    (hη : η ≤ 1) (hx : UniformTerminal γ 0 L (fixedWeight γ 0 x.val) H η)
    (hL : 2*M ≤ L) (a : S) (F : Set S) (pinned : Bool)
    (hpin : pinned = true → ReverseAt S γ x v m ε) :
    MarkedLeg S γ v (terminalWeight (terminal γ z x pinned) F a) M m
      (cost γ x.val v.val pinned) ε := by
  cases pinned
  · exact MarkedLeg.star hγ hs v ((PalmRule.full S hγ hs).mask F a) _ _ _
  have ht := atPin_nonneg hγ z x
  exact MarkedLeg.pin hγ (terminalWeight_nonneg ht F a)
    (by simpa only [terminal,if_true,atPin,hz,sub_zero] using mask_le ht F a)
    hx hL hη (hpin rfl)

end
end IsingLattice.Charges.Removal
