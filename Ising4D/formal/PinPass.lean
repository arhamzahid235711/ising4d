import Ising4D.formal.PinObstacle

/-!
# A retained two-current charge at the displaced mark

The earlier disconnection and both deleted masks stay inside the
leading term. A single reciprocal bound is needed at the displaced
mark. The price ratio multiplies the comparison error as well.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset IsingCurrent CurrentSwitch Price Detector ConnectedHit Narrow
open scoped Classical

variable {S : Finset Site} {γ β B C u J ε Z H η : ℝ}
  {r' R s m M N l p A L d : ℕ} {a b z v x : S} {F P : Set S}

def earlyPinPrice (γ u : ℝ) (z a b : S) (F : Set S) (r' d : ℕ) :=
  nearby (spinGraph S) (cutHoles z F r') (incidentPath (spinGraph S) γ z u)
    a b (palmWeight S γ) (palmWeight S γ) (radiusAt S z.val) d

def extensionHit (γ u : ℝ) (z a b x : S) (F : Set S) (l : ℕ) (v : S) :=
  pairAt (spinGraph S) (incidentStrength γ u z F) a b
    (terminalWeight (atPin γ z x) F a) (terminalWeight (palmWeight S γ) F b)
    {u | spinRadius S u ≤ l} {u | l < spinRadius S u} v

theorem extension_hit (g : MarkScale β γ B C s M m N R) (q : RootBound γ J)
    (hs : Summable (G γ)) (hu : u ∈ Set.Icc 0 γ) (hz : z.val = 0)
    (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1) (hF : F ⊆ P) (ha' : a ∉ F) (hb' : b ∉ F)
    (hr : M < r') (hv : l+N < spinRadius S v)
    (hR : R ≤ l) (hd : s+2 ≤ p) (hp : r'+2 ≤ p) (hp' : p ≤ A)
    (hd' : d ≤ s) (hL : 2*M ≤ L)
    (hok : ¬pinObstacle P v.val N) (hε : 0 ≤ ε) (hη : η ≤ 1)
    (hx : UniformTerminal γ 0 L (fixedWeight γ 0 x.val) H η)
    (qa : LegAt S γ a v p A m ε) (qb : LegAt S γ b v p A m ε)
    (qx : ReverseAt S γ x v m ε) (hi : pairInverse (markRef S γ v m) ≤ Z) (hZ : 0 ≤ Z) :
    extensionHit γ u z a b x F l v ≤
      shiftedPair γ x.val v.val * (J^2 * (earlyPinPrice γ u z a b F r' d * Z +
        priceError B C ε s M m N R)) := by
  have hw := cut_inputs g.lower hu hz ha hb hF ha' hb' hr hv hR g.displaced.lt.le
    hd hp hp' hok qa qb
  have hp₀ := PalmRule.full S g.lower hs
  have hx₀ := atPin_nonneg g.lower z x
  have hpin : terminalWeight (atPin γ z x) F a ≤ pin x (G γ x.val) := by
    have h := mask_le hx₀ F a
    simpa only [atPin,hz,sub_zero] using h
  have hpin' := MarkedLeg.pin g.lower (terminalWeight_nonneg hx₀ F a) hpin hx hL hη qx
  have hstar := MarkedLeg.star g.lower hs v (hp₀.mask F b) M m ε
  have hA : spinRadius S a ≤ s :=
    (maxRadius_le_l1 _).trans (ha.trans g.origin.small.pos)
  have hs' : s ≤ l := by have := g.origin.lt; have := g.distant; omega
  have hm := MarkedLeg.pair g hs hε hpin' hstar (hp₀.mask (cutHoles z F r') a)
    (hp₀.mask (cutHoles z F r') b) hA hd' (fun _ h => le_trans h hs') hw
  have he : radiusAt S z.val = spinRadius S := by funext v; simp [radiusAt,hz,spinRadius]
  have hp' := (nearby_bounds g.lower hs hu z (cutHoles z F r') a b d).1
  rw [he] at hp'
  rw [earlyPinPrice,he,← mul_assoc (shiftedPair _ _ _)]
  have hn : 0 ≤ G γ (v.val-a.val) * ratioCost γ x.val v.val * (G γ (v.val-b.val)*1) :=
    mul_nonneg (mul_nonneg (G_nonneg g.lower _) hpin'.out.price)
      (mul_nonneg (G_nonneg g.lower _) zero_le_one)
  exact hm.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hi hp') le_rfl) hn).trans
      (mul_le_mul_of_nonneg_right (shifted_pair_le q ha hb _ _)
        (add_nonneg (mul_nonneg hp' hZ) (g.price_nonneg hε))))

end
end IsingLattice.Charges
