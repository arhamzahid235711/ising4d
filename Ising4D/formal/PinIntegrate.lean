import Ising4D.formal.PinExtensionPrice
import Ising4D.formal.PinIdentity

/-!
# Both terminal assignments in the bond integral

The orientation is changed by exchanging the two currents, with the
terminal assignments exchanged at the same time. The holes are fixed.
An additive error is paid on at most eight bonds and both assignments.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent CurrentSwitch Price Detector ConnectedHit Finset MeasureTheory
open scoped Classical

variable {S : Finset Site} {β u : ℝ} {z b : S}

def pinMiddle (β : ℝ) (z b : S) (r : ℕ) (P : Set S) : ℝ :=
  globalCost (spinGraph S) β z (beforeMark S z r P) (atPin β z b) (palmWeight S β)

def bondSum (z : S) (A : S → S → ℝ) :=
  ∑ e, speed (spinGraph S) z e *
    (A ((spinGraph S).left e) ((spinGraph S).right e) +
      A ((spinGraph S).right e) ((spinGraph S).left e))

theorem bond_contact (β u : ℝ) (z : S) (F : Set S) (h k : S → ℝ) :
    contact (spinGraph S) β z F h k u =
    bondSum z (fun a b => apart (spinGraph S) (incidentPath (spinGraph S) β z u) a b h k F) := by
  unfold contact bondSum
  refine sum_congr rfl fun e _ => ?_
  rw [apart_swap S _ ((spinGraph S).left e) _ k h]

theorem bond_local (β u : ℝ) (z : S) (F : Set S) (h k : S → ℝ) (d : ℕ) :
    localContact (spinGraph S) β z F h k (radiusAt S z.val) d u =
    bondSum z (fun a b => nearby (spinGraph S) F (incidentPath (spinGraph S) β z u)
      a b h k (radiusAt S z.val) d) := by
  unfold localContact bondSum
  refine sum_congr rfl fun e _ => ?_
  rw [nearby_flip β u z ((spinGraph S).left e) _ F k h]

theorem incident_endpoints (hz : z.val = 0) (e : bonds S) (h : incident (spinGraph S) {z} e) :
    l1 ((spinGraph S).left e).val ≤ 1 ∧ l1 ((spinGraph S).right e).val ≤ 1 := by
  have hl : l1 (((spinGraph S).right e).val-((spinGraph S).left e).val) = 1 :=
    (nearest _ _).mpr (Or.inl (mem_bonds.mp e.property).2)
  rcases h with ha|hb
  · change (spinGraph S).left e = z at ha
    rw [ha,hz,sub_zero] at hl
    rw [ha,hz,hl]
    simp [l1]
  · change (spinGraph S).right e = z at hb
    rw [hb,hz,zero_sub,l1_neg] at hl
    rw [hb,hz,hl]
    simp [l1]

theorem bond_price (hz : z.val = 0) (A B C : S → S → ℝ) (L D : ℝ) (hD : 0 ≤ D)
    (h : ∀ a b : S, l1 a.val ≤ 1 → l1 b.val ≤ 1 → A a b-B a b ≤ L*C a b+D) :
    bondSum z A-bondSum z B ≤ L*bondSum z C+16*D := by
  have ht : (∑ e, speed (spinGraph S) z e * (D+D)) ≤ 16*D := by
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (speed_le z) (add_nonneg hD hD)).trans_eq (by ring)
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [bondSum,bondSum,bondSum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases hi : incident (spinGraph S) {z} e
  · obtain ⟨ha,hb⟩ := incident_endpoints hz e hi
    simp only [speed,if_pos hi,one_mul]
    linarith only [h _ _ ha hb,h _ _ hb ha]
  simp [speed,hi]

theorem integrated_price (hβ : 0 ≤ β) (f g h : ℝ → ℝ) (L D : ℝ)
    (hf : IntervalIntegrable f volume 0 β) (hg : IntervalIntegrable g volume 0 β)
    (hh : IntervalIntegrable h volume 0 β)
    (hp : ∀ u ∈ Set.Icc 0 β, f u-g u ≤ L*h u + 16*D) :
    (∫ u in (0:ℝ)..β, f u)-(∫ u in (0:ℝ)..β, g u) ≤
      L*(∫ u in (0:ℝ)..β, h u)+β*(16*D) := by
  have hd : IntervalIntegrable (fun _ : ℝ => 16*D) volume 0 β := intervalIntegrable_const
  have hu := intervalIntegral.integral_mono_on hβ (hf.sub hg) ((hh.const_mul L).add hd) hp
  rw [intervalIntegral.integral_sub hf hg,intervalIntegral.integral_add (hh.const_mul L) hd,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hu
  exact hu

theorem pin_middle_price (hβ : 0 ≤ β) (hz : z.val = 0) (b : S) (F F' V : Set S)
    (d : ℕ) (L D : ℝ) (hD : 0 ≤ D)
    (hp : ∀ a c : S, l1 a.val ≤ 1 → l1 c.val ≤ 1 → ∀ u ∈ Set.Icc 0 β,
      let j := incidentPath (spinGraph S) β z u
      apart (spinGraph S) j a c (atPin β z b) (palmWeight S β) F -
        apart (spinGraph S) j a c (atPin β z b) (palmWeight S β) F' ≤
      L*nearby (spinGraph S) V j a c (palmWeight S β) (palmWeight S β) (radiusAt S z.val) d + D) :
    globalCost (spinGraph S) β z F (atPin β z b) (palmWeight S β) -
      globalCost (spinGraph S) β z F' (atPin β z b) (palmWeight S β) ≤
    L * localCost (spinGraph S) β z V (palmWeight S β) (palmWeight S β) (radiusAt S z.val) d +
      β*(16*D) := by
  refine integrated_price hβ _ _ _ L D
    (integrable_contact _ _ _ _ _ _ hβ) (integrable_contact _ _ _ _ _ _ hβ)
    (integrable_localContact _ _ _ _ _ _ _ _ hβ) ?_
  intro u hu
  rw [bond_contact,bond_contact,bond_local]
  exact bond_price hz _ _ _ L D hD fun a c ha hc => hp a c ha hc u hu

theorem pin_local_price (hβ : 0 ≤ β) (hz : z.val = 0) (b : S) (F V : Set S)
    (d d' : ℕ) (L D : ℝ) (hD : 0 ≤ D)
    (hp : ∀ a c : S, l1 a.val ≤ 1 → l1 c.val ≤ 1 → ∀ u ∈ Set.Icc 0 β,
      let j := incidentPath (spinGraph S) β z u
      nearby (spinGraph S) F j a c (atPin β z b) (palmWeight S β) (radiusAt S z.val) d -
        apart (spinGraph S) j a c (atPin β z b) (palmWeight S β) F ≤
      L*nearby (spinGraph S) V j a c (palmWeight S β) (palmWeight S β) (radiusAt S z.val) d' + D) :
    localCost (spinGraph S) β z F (atPin β z b) (palmWeight S β) (radiusAt S z.val) d -
      globalCost (spinGraph S) β z F (atPin β z b) (palmWeight S β) ≤
    L * localCost (spinGraph S) β z V (palmWeight S β) (palmWeight S β) (radiusAt S z.val) d' +
      β*(16*D) := by
  refine integrated_price hβ _ _ _ L D
    (integrable_localContact _ _ _ _ _ _ _ _ hβ) (integrable_contact _ _ _ _ _ _ hβ)
    (integrable_localContact _ _ _ _ _ _ _ _ hβ) ?_
  intro u hu
  rw [bond_local,bond_contact,bond_local]
  exact bond_price hz _ _ _ L D hD fun a c ha hc => hp a c ha hc u hu

end
end IsingLattice.Charges
