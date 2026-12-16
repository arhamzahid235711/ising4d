import Ising4D.formal.PinBetween
import Ising4D.formal.PriceRestoreEvent

/-!
# Full extension with a fixed pin, before averaging the earlier holes

Both detour costs are paid before the reciprocal estimate. The
normalization of the pin remains the infinite-lattice row G(x).
-/

namespace IsingLattice.Charges
noncomputable section
open Finset IsingCurrent CurrentSwitch Price Detector ConnectedHit Narrow
open scoped Classical

variable {S : Finset Site} {γ β B C K u J ε Z H η : ℝ}
  {r r' R s m M N l p A L d D W : ℕ} {a b z x : S} {P : Set S}

theorem pin_extend_full (g₁ : PathScales β B C K l D) (g₂ : PathScales β B C K D W)
    (hγ : 0 ≤ γ) (hβ : γ ≤ β) (hs : Summable (G γ))
    (hu : u ∈ Set.Icc 0 γ) (hz : z.val = 0) (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1)
    (hl' : 1 ≤ l) (hl : l ≤ D) (hD : D ≤ W) (hL : 2*D ≤ L) (hη : η ≤ 1)
    (hx : UniformTerminal γ 0 L (fixedWeight γ 0 x.val) H η) (F : Set S) :
    nearby (spinGraph S) F (incidentPath (spinGraph S) γ z u) a b
      (atPin γ z x) (palmWeight S γ) (radiusAt S z.val) W -
    apart (spinGraph S) (incidentPath (spinGraph S) γ z u) a b
      (atPin γ z x) (palmWeight S γ) F ≤
    displacedBetween γ u z a b x F l + 2*routeError K l D W := by
  let j := incidentStrength γ u z F
  have hj := incidentStrength_nonneg hγ hu.1 z F
  have hub := incidentStrength_le hγ hu.2 z F
  have hp := atPin_nonneg hγ z x
  have ht := weight_nonneg_palm (S := S) hγ hs
  have hh : atPin γ z x ≤ pin x (G γ x.val) := by simp [atPin,hz]
  have he : radiusAt S z.val = spinRadius S := by funext v; simp [radiusAt,hz,spinRadius]
  have ha' : radiusAt S 0 a ≤ l := by
    rw [radiusAt,sub_zero]
    exact (maxRadius_le_l1 a.val).trans (ha.trans hl')
  have hb' : radiusAt S 0 b ≤ D := by
    rw [radiusAt,sub_zero]
    exact (maxRadius_le_l1 b.val).trans (hb.trans (hl'.trans hl))
  have hd := detourError_rate (F := 2) (H := 1) g₁ g₂ hl hD S 0 j hj
    (fun e => (hub e).trans hβ) a b ha' hb' F F _ _ hp ht
    (fun y hy => (pin_row hγ hj hub hh hx y (by
      rw [radiusAt,sub_zero] at hy
      exact hy.trans hL)).trans (by linarith only [hη]))
    (fun y _ => terminal_cap_palm hγ hs j hj hub y _ le_rfl)
  have h0 : radiusAt S 0 = spinRadius S := by funext v; simp [radiusAt,spinRadius]
  rw [h0,mul_one] at hd
  rw [he,nearby,apart_erase]
  exact (extend_full (spinGraph S) _ a b _ _ (spinRadius S) l D W ((maxRadius_le_l1 a.val).trans
    (ha.trans (hl'.trans hl))) hD hj (terminalWeight_nonneg hp F a)
    (terminalWeight_nonneg ht F b)).trans (add_le_add le_rfl hd)

/-- Geometric parameters for one application of the full extension.
The two different cutoffs r and l both enter. -/
structure ExtensionFrame (β γ B C K : ℝ) (s M m N R l D W d r' r p A L : ℕ) : Prop where
  scale : MarkScale β γ B C s M m N R
  near : PathScales β B C K l D
  outer : PathScales β B C K D W
  small : d ≤ s
  agree : M < r'
  fewer : r' ≤ r
  room : R ≤ l
  leg : s+2 ≤ p
  mask : r'+2 ≤ p
  window : p ≤ A
  detector : l ≤ D
  wider : D ≤ W
  inside : 2*D ≤ L

theorem ExtensionFrame.full (g : ExtensionFrame β γ B C K s M m N R l D W d r' r p A L)
    (q : RootBound γ J) (hs : Summable (G γ)) (hu : u ∈ Set.Icc 0 γ) (hz : z.val = 0)
    (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1) (hε : 0 ≤ ε) (hη : η ≤ 1)
    (hx : UniformTerminal γ 0 L (fixedWeight γ 0 x.val) H η)
    (hZ : 0 ≤ Z) (good : Site → Prop) (hh : pinSample γ ε Z S a b x p A m good)
    (P : Set S) :
    nearby (spinGraph S) (beforeMark S z r P) (incidentPath (spinGraph S) γ z u) a b
      (atPin γ z x) (palmWeight S γ) (radiusAt S z.val) W -
    apart (spinGraph S) (incidentPath (spinGraph S) γ z u) a b
      (atPin γ z x) (palmWeight S γ) (beforeMark S z r P) ≤
      shiftedTail γ x.val l * (J^2 * (nearby (spinGraph S) (beforeMark S z r' P)
        (incidentPath (spinGraph S) γ z u) a b (palmWeight S γ) (palmWeight S γ)
        (radiusAt S z.val) d * Z + priceError B C ε s M m N R)) +
      pinReject γ x.val a.val b.val l S good + pinFringe γ x.val a.val b.val l N S +
      J^2 * shiftedObstacles γ x.val l N P + 2*routeError K l D W := by
  have hL : 2*M ≤ L := by
    have := g.scale.distant
    have := g.room
    have := g.detector
    have := g.inside
    omega
  have h := extension_between g.scale q hs hu hz ha hb (beforeMark_subset z r P)
    g.agree g.room g.leg g.mask g.window g.small hL hε hη hx hZ good hh
  rw [earlyPinPrice,beforeMark_cut z P g.fewer] at h
  exact (pin_extend_full g.near g.outer g.scale.lower g.scale.upper hs hu hz ha hb
    (by have := g.scale.origin.small.pos; have := g.scale.origin.lt; have := g.scale.distant; have := g.room; omega)
    g.detector g.wider g.inside hη hx _).trans (add_le_add h le_rfl)

end
end IsingLattice.Charges
