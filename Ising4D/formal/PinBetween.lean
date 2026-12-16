import Ising4D.formal.PinPass
import Ising4D.formal.PinCostSum

/-!
# The retained extension and its three exceptions

Both incident roots can encounter a deletion. In that case the pair
mass is zero, even if a mark happens to coincide with a terminal.
Otherwise the product comparisons are applied in the two masked
graphs without dividing by their masses.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset IsingCurrent CurrentSwitch Price Detector ConnectedHit Narrow
open scoped Classical

variable {S : Finset Site} {γ β B C u J ε Z H η : ℝ}
  {r' R s m M N l p A L d : ℕ} {a b z v x : S} {F P : Set S}

theorem extension_hit_zero (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hu : 0 ≤ u)
    (z x : S) (l : ℕ) (v : S) (h : a ∈ F ∨ b ∈ F) :
    extensionHit γ u z a b x F l v ≤ 0 := by
  have hw := atPin_nonneg hγ z x
  have ht := weight_nonneg_palm (S := S) hγ hs
  refine (pairAt_raw _ _ _ _ _ _ _ _ _ (incidentStrength_nonneg hγ hu z F)
    (terminalWeight_nonneg hw F a) (terminalWeight_nonneg ht F b)).trans ?_
  rcases h with ha|hb
  · simp [legs,amount,Ordered.row,terminalWeight,ha]
  · simp [legs,amount,Ordered.row,terminalWeight,hb]

def displacedBetween (γ u : ℝ) (z a b x : S) (F : Set S) (l : ℕ) :=
  Price.between (spinGraph S) (incidentStrength γ u z F) a b
    (terminalWeight (atPin γ z x) F a) (terminalWeight (palmWeight S γ) F b)
    {u | spinRadius S u ≤ l} {u | l < spinRadius S u}

def pinReject (γ : ℝ) (x a b : Site) (l : ℕ) (S : Finset Site) (good : Site → Prop) :=
  ∑ v ∈ beyond S l, if good v then 0 else rawShift γ x a b v

def pinFringe (γ : ℝ) (x a b : Site) (l N : ℕ) (S : Finset Site) :=
  ∑ v ∈ beyond S l, if maxRadius v ≤ l+N then rawShift γ x a b v else 0

def pinSample (γ ε Z : ℝ) (S : Finset Site) (a b x : S) (p A m : ℕ)
    (good : Site → Prop) : Prop :=
  ∀ v : S, good v.val → LegAt S γ a v p A m ε ∧ LegAt S γ b v p A m ε ∧
    ReverseAt S γ x v m ε ∧ pairInverse (markRef S γ v m) ≤ Z

theorem extension_between (g : MarkScale β γ B C s M m N R) (q : RootBound γ J)
    (hs : Summable (G γ)) (hu : u ∈ Set.Icc 0 γ) (hz : z.val = 0)
    (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1) (hF : F ⊆ P)
    (hr : M < r') (hR : R ≤ l) (hd : s+2 ≤ p) (hp : r'+2 ≤ p) (hp' : p ≤ A)
    (hd' : d ≤ s) (hL : 2*M ≤ L) (hε : 0 ≤ ε) (hη : η ≤ 1)
    (hx : UniformTerminal γ 0 L (fixedWeight γ 0 x.val) H η)
    (hZ : 0 ≤ Z) (good : Site → Prop) (hh : pinSample γ ε Z S a b x p A m good) :
    displacedBetween γ u z a b x F l ≤
      shiftedTail γ x.val l * (J^2 * (earlyPinPrice γ u z a b F r' d * Z +
        priceError B C ε s M m N R)) +
      pinReject γ x.val a.val b.val l S good + pinFringe γ x.val a.val b.val l N S +
      J^2 * shiftedObstacles γ x.val l N P := by
  have hw := atPin_nonneg g.lower z x
  have ht := (PalmRule.full S g.lower hs).mask F b
  have hp₀ := (nearby_bounds g.lower hs hu z (cutHoles z F r') a b d).1
  have hc : 0 ≤ J^2 * (earlyPinPrice γ u z a b F r' d * Z +
      priceError B C ε s M m N R) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hp₀ hZ) (g.price_nonneg hε))
  refine sum_shifted_between q hs (incidentStrength_nonneg g.lower hu.1 z F)
    (incidentStrength_le g.lower hu.2 z F) hz (terminalWeight_nonneg hw F a)
    (mask_le hw F a) ht ha hb hc good ?_
  intro v hv hv' hok
  by_cases h : a ∈ F ∨ b ∈ F
  · exact (extension_hit_zero g.lower hs hu.1 z x l v h).trans
      (mul_nonneg (shiftedPair_nonneg g.lower _ _) hc)
  obtain ⟨qa,qb,qx,hi⟩ := hh v hv'
  exact extension_hit g q hs hu hz ha hb hF (not_or.mp h).1 (not_or.mp h).2 hr hv
    hR hd hp hp' hd' hL hok hε hη hx qa qb qx hi hZ

end
end IsingLattice.Charges
