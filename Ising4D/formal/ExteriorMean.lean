import Ising4D.formal.ExteriorShift
import Ising4D.formal.GestSplit
import Ising4D.formal.RateRaw

/-!
# Exterior disconnection under the actual law of the earlier component

The average is taken over the entire component. It is not a conditional
average over disjoint configurations. The infinite-volume limit of the
comparison term uses the current disconnection identity at fixed holes.
-/

namespace IsingLattice.Gest
noncomputable section
open Finset Filter Real Thermal Narrow PalmEstimate IsingCurrent Depleted Cylinder Charges
open IsingLattice.Thermal.Physical
open scoped Classical Topology

variable {K t s γ : ℝ} {S : Finset Site}

theorem avg_cost {α : Type*} (W : PalmWeights α) {f g c : α → ℝ} {M D : ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) (hc : ∀ i, |c i| ≤ M)
    (h : ∀ i, |f i - g i| ≤ D + c i) : |W.avg f - W.avg g| ≤ D + W.avg c := by
  have hh (i) : |D + c i| ≤ |D| + M :=
    (abs_add_le D (c i)).trans (add_le_add le_rfl (hc i))
  have hu {x y : α → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
      (he : ∀ i, x i - y i ≤ D + c i) : W.avg x - W.avg y ≤ D + W.avg c := by
    have hd (i) : |x i-y i| ≤ 1+1 :=
      (abs_sub _ _).trans (add_le_add (hx i) (hy i))
    have hp : ∀ _ : α, |D| ≤ |D| := fun _ => le_rfl
    have hw := W.avg_le hd hh he
    rw [W.avg_sub hx hy,W.avg_add (f := fun _ => D) hp hc,W.avg_const] at hw
    exact hw
  exact abs_sub_le_iff.mpr ⟨hu hf hg (fun i => (le_abs_self _).trans (h i)),
    hu hg hf (fun i => (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (h i)))⟩

def earlierPrice (t s : ℝ) (a b : Site) (S Q : Finset Site) : ℝ :=
  finiteApart (survive S (retain 0 ↑(box (radius 330 t)) Q)) (betaC-s) a b

theorem finiteApart_cap (hγ : 0 ≤ γ) (hg : Summable (G γ)) (S : Finset Site) (a b : Site) :
    |finiteApart S γ a b| ≤ 1 := by
  rw [abs_of_nonneg (finiteApart_nonneg S hγ a b)]
  exact (sub_nonneg.mp (interaction_nonneg S hγ hg a b)).trans
    (mul_le_one₀ (row_le S hγ hg a) (row_nonneg S hγ hg b) (row_le S hγ hg b))

theorem earlierPrice_tendsto (t : ℝ) (hγ : 0 ≤ betaC-s) (hg : Summable (G (betaC-s)))
    (a b : Site) :
    Tendsto (fun S => (palmWeights hγ hg 0).avg (earlierPrice t s a b S)) atTop
      (𝓝 (Thermal.Physical.survivor t s a b)) := by
  let f := fun Q => freeApart (betaC-s) a b (retain 0 ↑(box (radius 330 t)) Q)
  exact avg_pointwise _ _ f (fun _ _ => finiteApart_cap hγ hg _ _ _)
    (fun Q => apart_tendsto hγ hg a b _)

theorem ShiftAt.bare (h : ShiftAt K t s S) (a b : S)
    (ha : maxRadius a.val ≤ radius 350 t) (hb : maxRadius b.val ≤ radius 350 t)
    (hd : radius 350 t ≤ maxRadius (a.val-b.val)) :
    |exterior S (betaC-s) ∅ a b (wall t) - finiteApart S (betaC-s) a.val b.val| ≤ K*(√(B t))⁻¹ := by
  simpa only [survive_empty,maskPrice_empty,add_zero] using h a b ha hb hd ∅ ∅ (Set.empty_subset _)

theorem ShiftAt.masked (h : ShiftAt K t s S) (hγ : 0 ≤ betaC-s)
    (hg : Summable (G (betaC-s))) (a b : S)
    (ha : maxRadius a.val ≤ radius 350 t) (hb : maxRadius b.val ≤ radius 350 t)
    (hd : radius 350 t ≤ maxRadius (a.val-b.val))
    (hp : (palmWeights hγ hg 0).avg (maskPrice t s a.val b.val) ≤ (√(B t))⁻¹) :
    |(palmWeights hγ hg 0).avg
        (fun Q => exterior S (betaC-s) (retain 0 ↑(box (radius 330 t)) Q) a b (wall t)) -
      (palmWeights hγ hg 0).avg (earlierPrice t s a.val b.val S)| ≤ (K+1)*(√(B t))⁻¹ := by
  rw [add_mul,one_mul]
  apply le_trans _ (add_le_add le_rfl hp)
  apply avg_cost
  · intro Q
    have hv := exterior_bounds hγ hg (retain 0 ↑(box (radius 330 t)) Q) a b (wall t)
    exact (abs_of_nonneg hv.1).le.trans hv.2
  · exact fun _ => finiteApart_cap hγ hg _ _ _
  · exact fun Q => maskCost_abs hγ hg _ _ _ _ _ Q
  intro Q
  apply h a b ha hb hd Q (retain 0 ↑(box (radius 330 t)) Q)
  exact fun z hz => ⟨(mem_earlier _ _ _).mp hz.1 |>.1,hz.2⟩

end
end IsingLattice.Gest
