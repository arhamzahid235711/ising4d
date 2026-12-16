import Ising4D.formal.PinRestore

/-!
# Comparing both pins in the incident derivative

The first change is made on the arm rooted at the neighbour, holding
the arm rooted at the mark fixed. Its old mass is then at most one.
This choice works on every individual edge and in both terminal
assignments. Interchanging the two currents is legitimate even when
the two endpoint labels coincide.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent Price ConnectedHit Detector Finset MeasureTheory
open scoped Classical

variable {S : Finset Site} {β β₀ γ u B C ε : ℝ} {r d m M : ℕ} {z x y a : S}

def twoMove (β₀ B C ε : ℝ) (d r : ℕ) :=
  moveError β₀ B C ε d r + moveError β₀ B C ε d r

theorem nearby_pins (g : GapScale γ B C d r) (h₀ : 0 < β₀) (hb : β₀ ≤ β)
    (hbg : β ≤ γ) (hs : Summable (G β)) (he : 0 ≤ ε)
    (hr : r+1 ≤ m) (hx : PinAt S β z.val x.val m M ε) (hy : PinAt S β z.val y.val m M ε)
    (hu : u ∈ Set.Icc 0 β) (F : Set S) (ha : l1 (a.val-z.val) ≤ 1) :
    nearby (spinGraph S) F (incidentPath (spinGraph S) β z u) a z
        (atPin β z x) (atPin β z y) (radiusAt S z.val) d ≤
      nearby (spinGraph S) (cutHoles z F r) (incidentPath (spinGraph S) β z u) a z
        (palmWeight S β) (palmWeight S β) (radiusAt S z.val) d + twoMove β₀ B C ε d r := by
  let T := cutHoles z F r
  have hβ := h₀.le.trans hb
  have hj := incidentStrength_nonneg hβ hu.1 z F
  have hk := incidentStrength_nonneg hβ hu.1 z T
  have hp := weight_nonneg_palm (S := S) hβ hs
  have hn := terminalWeight_nonneg hp T
  have hm (v : S) := weight_cap_palm hβ hs _ hk (incidentStrength_le hβ hu.2 z T) v _
    (mask_le hp T v)
  have hm' := pin_amount_one hβ hj (incidentStrength_le hβ hu.2 z F) z y _
    (mask_le (atPin_nonneg hβ z y) F z)
  have hi (e) (h : ¬ above (spinGraph S) (radiusAt S z.val) d e) :
      insideCut S z.val d e := not_lt.mp (fun h' => h (Or.inl h'))
  exact Held.localJ_le (pin_restore g h₀ hb hbg hs he hr hx hu F ha)
    (pin_restore g h₀ hb hbg hs he hr hy hu F (a := z) (by simp [l1]))
    hj hk (hn a) (terminalWeight_nonneg (atPin_nonneg hβ z y) F z) (hn z)
    (hm a) hm' (hm z) (moveError_nonneg g h₀ he) _ _ hi hi

theorem nearby_flip (β u : ℝ) (z a b : S) (F : Set S) (h k : S → ℝ) (d : ℕ) :
    nearby (spinGraph S) F (incidentPath (spinGraph S) β z u) a b h k (radiusAt S z.val) d =
    nearby (spinGraph S) F (incidentPath (spinGraph S) β z u) b a k h (radiusAt S z.val) d :=
  localJ_flip _ _ _ _ _ _ _ _

theorem nearby_edge (g : GapScale γ B C d r) (h₀ : 0 < β₀) (hb : β₀ ≤ β)
    (hbg : β ≤ γ) (hs : Summable (G β)) (he : 0 ≤ ε)
    (hr : r+1 ≤ m) (hx : PinAt S β z.val x.val m M ε) (hy : PinAt S β z.val y.val m M ε)
    (hu : u ∈ Set.Icc 0 β) (F : Set S) (e : bonds S) (hi : incident (spinGraph S) {z} e) :
    nearby (spinGraph S) F (incidentPath (spinGraph S) β z u)
        ((spinGraph S).left e) ((spinGraph S).right e)
        (atPin β z x) (atPin β z y) (radiusAt S z.val) d ≤
      nearby (spinGraph S) (cutHoles z F r) (incidentPath (spinGraph S) β z u)
        ((spinGraph S).left e) ((spinGraph S).right e)
        (palmWeight S β) (palmWeight S β) (radiusAt S z.val) d + twoMove β₀ B C ε d r := by
  have hl : l1 (((spinGraph S).right e).val-((spinGraph S).left e).val) = 1 :=
    (nearest _ _).mpr (Or.inl (mem_bonds.mp e.property).2)
  rcases hi with ha|hb'
  · change (spinGraph S).left e = z at ha
    rw [ha] at hl ⊢
    rw [nearby_flip,nearby_flip β u z z _ (cutHoles z F r)]
    exact nearby_pins g h₀ hb hbg hs he hr hy hx hu F hl.le
  change (spinGraph S).right e = z at hb'
  rw [hb'] at hl ⊢
  rw [← neg_sub,l1_neg] at hl
  exact nearby_pins g h₀ hb hbg hs he hr hx hy hu F hl.le

theorem localContact_pins (g : GapScale γ B C d r) (h₀ : 0 < β₀) (hb : β₀ ≤ β)
    (hbg : β ≤ γ) (hs : Summable (G β)) (he : 0 ≤ ε)
    (hr : r+1 ≤ m) (hx : PinAt S β z.val x.val m M ε) (hy : PinAt S β z.val y.val m M ε)
    (hu : u ∈ Set.Icc 0 β) (F : Set S) :
    localContact (spinGraph S) β z F (atPin β z x) (atPin β z y) (radiusAt S z.val) d u ≤
      localContact (spinGraph S) β z (cutHoles z F r) (palmWeight S β) (palmWeight S β)
        (radiusAt S z.val) d u + 16 * twoMove β₀ B C ε d r := by
  let D := twoMove β₀ B C ε d r
  have hp := moveError_nonneg g h₀ he
  have hd : 0 ≤ D := add_nonneg hp hp
  have ht : (∑ e, speed (spinGraph S) z e * (D+D)) ≤ 16 * twoMove β₀ B C ε d r := by
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (speed_le z) (add_nonneg hd hd)).trans_eq
      (by unfold D; ring)
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [localContact,localContact,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases h : incident (spinGraph S) {z} e
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (speed_nonneg z e)
    exact (add_le_add (nearby_edge g h₀ hb hbg hs he hr hx hy hu F e h)
      (nearby_edge g h₀ hb hbg hs he hr hy hx hu F e h)).trans_eq (add_add_add_comm _ _ _ _)
  simp [speed,h]

def chargePinError (β β₀ B C ε : ℝ) (d r : ℕ) := β * (16 * twoMove β₀ B C ε d r)

theorem localCost_pins (g : GapScale γ B C d r) (h₀ : 0 < β₀) (hb : β₀ ≤ β)
    (hbg : β ≤ γ) (hs : Summable (G β)) (he : 0 ≤ ε)
    (hr : r+1 ≤ m) (hx : PinAt S β z.val x.val m M ε) (hy : PinAt S β z.val y.val m M ε)
    (F : Set S) :
    localCost (spinGraph S) β z F (atPin β z x) (atPin β z y) (radiusAt S z.val) d ≤
      localCost (spinGraph S) β z (cutHoles z F r) (palmWeight S β) (palmWeight S β)
        (radiusAt S z.val) d + chargePinError β β₀ B C ε d r := by
  have hβ := h₀.le.trans hb
  have hi (T : Set S) (h k : S → ℝ) := integrable_localContact (spinGraph S) β z T h k
    (radiusAt S z.val) d hβ
  have hc : IntervalIntegrable (fun _ : ℝ => 16 * twoMove β₀ B C ε d r) volume 0 β :=
    intervalIntegrable_const
  have hu := intervalIntegral.integral_mono_on hβ (hi F (atPin β z x) (atPin β z y))
    ((hi (cutHoles z F r) (palmWeight S β) (palmWeight S β)).add hc) (fun u hu =>
      localContact_pins g h₀ hb hbg hs he hr hx hy hu F)
  rw [intervalIntegral.integral_add (hi _ _ _) hc,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul] at hu
  exact hu

end
end IsingLattice.Charges
