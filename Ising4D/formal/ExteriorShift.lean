import Ising4D.formal.ExteriorTest
import Ising4D.formal.ExteriorBudget

/-!
# Exterior-to-free comparison with an explicit random remainder

At the two displaced roots the detector is the only restriction.
The absolute error before averaging is a deterministic price and
a term for marks close to exterior holes of the sampled component.
-/

namespace IsingLattice.Gest
noncomputable section
open Finset Filter Real Thermal Narrow PalmEstimate IsingCurrent Price Depleted
open IsingLattice.Thermal.Physical
open scoped Classical Topology

/-- The finite comparison is simultaneous in every choice of the
earlier sites. W can be any subset of the sampled sites outside R330. -/
def ShiftAt (K t s : ℝ) (S : Finset Site) :=
  ∀ a b : S, maxRadius a.val ≤ radius 350 t → maxRadius b.val ≤ radius 350 t →
    radius 350 t ≤ maxRadius (a.val-b.val) →
    ∀ Q : Finset Site, ∀ W : Set Site, W ⊆ (↑Q : Set Site) \ ↑(box (radius 330 t)) →
    |exterior S (betaC-s) W a b (wall t) -
      finiteApart (survive S W) (betaC-s) a.val b.val| ≤
      K*(√(B t))⁻¹ + maskPrice t s a.val b.val Q

theorem shifted :
    ∃ K, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ᶠ S : Finset Site in atTop, ShiftAt K t s S := by
  obtain ⟨D,hD,hp⟩ := between_budget
  obtain ⟨K,hK,hk⟩ := physical
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [hp,hk,price_region,price_time,physical_upper 2,physical_lower hK.le 2,
    wall_eq,radius_order (by norm_num : (0:ℝ)<320) (by norm_num : (320:ℝ)<350) 1]
      with t hd g hr ht he hf hw hm s hs
  obtain ⟨hγ,hc,hg⟩ := (hr s hs).cut.subcritical
  have hh := (ht s hs).short
  rw [Real.rpow_two] at he hf
  have hu := he.trans hh
  have hv := hf.trans hh
  have hw' : radius 350 t ≤ (wall t).m := by rw [hw.1]; simpa using hm
  filter_upwards [hd s hs] with S hS a b ha hb hsep Q W hW
  let j := eraseSites (spinGraph S) (pullback S W) (fun _ => betaC-s)
  have hj : ∀ e, 0 ≤ j e := eraseSites_nonneg _ _ _ (fun _ => hγ)
  have hub : ∀ e, j e ≤ betaC-s := erase_le (fun _ => hγ) (pullback S W)
  have hrule := (PalmRule.full S hγ hg).mask (pullback S W)
  have h₁ := Scales.exterior_lower g hγ hg hc hj hub (hrule a) (hrule b) a b
  have h₂ := Scales.exterior_upper g hK.le hγ hg hc hj hub (hrule a) (hrule b)
    (ha.trans hw') (hb.trans hw') (radius 300 t + radius 350 t) (Nat.le_add_right _ _)
  have h₃ := hS a b ha hb hsep Q W hW
  have ha' : finiteApart (survive S W) (betaC-s) a.val b.val =
      Price.apart (spinGraph S) (fun _ => betaC-s) a b (palmWeight S (betaC-s))
        (palmWeight S (betaC-s)) (pullback S W) := by
    rw [apart_in (survive_subset S W) hγ a b,exterior_survive]
    rfl
  have h₄ : 0 ≤ maskPrice t s a.val b.val Q := maskCost_nonneg hγ _ _ _ _ _ _
  rw [exterior_eq,ha',apart_erase]
  dsimp only at h₃ ⊢
  unfold j at h₁ h₂
  rw [abs_le]
  constructor
  · linarith only [h₁,hu,h₄,mul_nonneg hD.le (inv_nonneg.mpr (sqrt_nonneg (B t)))]
  · linarith only [h₂,hv,h₃]

end
end IsingLattice.Gest
