import Ising4D.formal.PalmArms
import Ising4D.formal.GestCut
import Ising4D.formal.ChargeIntegral

/-!
# Averaging the old graph under the full rooted Palm law

A split of the earlier holes into X and U may depend on the observed
finite component and the volume. Its union must be the earlier set.
The isolated-site contribution to g is kept as a separate square.
-/

namespace IsingCurrent.Price
noncomputable section
open Finset Ordered
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem weight_union (h : V → ℝ) (X U : Set V) (a : V) :
    terminalWeight (terminalWeight h X a) U a = terminalWeight h (X ∪ U) a := by
  funext x
  unfold terminalWeight
  simp only [Set.mem_union]
  split_ifs <;> first | rfl | tauto

theorem apart_union (G : Bonds E V) (J : E → ℝ) (a b : V) (h k : V → ℝ)
    (X U : Set V) :
    apart G (eraseSites G X J) a b (terminalWeight h X a) (terminalWeight k X b) U =
      apart G J a b h k (X ∪ U) := by
  rw [apart_erase G _ a b _ _ U,apart_erase G _ a b _ _ (X ∪ U),
    weight_union,weight_union,eraseSites_twice]

end
end IsingCurrent.Price

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent Price Charges Depleted Finset Filter MeasureTheory
open scoped Classical Topology

variable {S : Finset Site} {γ : ℝ}

def oldTerm (γ : ℝ) (p : S) (X U : Set S) (u : ℝ) (a b : S) : ℝ :=
  Price.apart (spinGraph S) (eraseSites (spinGraph S) X (incidentPath (spinGraph S) γ p u))
    a b (terminalWeight (palmWeight S γ) X a) (terminalWeight (palmWeight S γ) X b) U

def oldDensity (γ : ℝ) (p : S) (X U : Set S) (u : ℝ) : ℝ :=
  ∑ e : bonds S, speed (spinGraph S) p e *
    (2 * oldTerm γ p X U u ((spinGraph S).left e) ((spinGraph S).right e))

theorem old_contact (γ : ℝ) (p : S) (X U : Set S) :
    oldDensity γ p X U =
      contact (spinGraph S) γ p (X ∪ U) (palmWeight S γ) (palmWeight S γ) := by
  funext u
  simp only [oldDensity,oldTerm,apart_union,two_mul,contact]

theorem old_integrable (hγ : 0 ≤ γ) (p : S) (X U : Set S) :
    IntervalIntegrable (oldDensity γ p X U) volume 0 γ := by
  rw [old_contact]
  exact integrable_contact _ _ _ _ _ _ hγ

theorem old_eq (P : Finset Site) (p : S) (hp : p.val = 0) (X U : Set S)
    (hXU : X ∪ U = pullback S (earlier 0 P)) (hγ : 0 ≤ γ) :
    (∫ u in (0:ℝ)..γ, oldDensity γ p X U u) =
      testedCost γ (earlier 0 P) (Charges.star γ) S - (chi γ)⁻¹^2 := by
  have hn : p ∉ pullback S (earlier 0 P) := by
    change p.val ∉ earlier 0 P
    rw [hp]
    intro h
    obtain ⟨_,i,_,hi⟩ := (mem_earlier _ _ _).mp h
    exact lt_irrefl _ hi
  rw [old_contact,hXU,testedCost_in γ _ p hp]
  change globalCost (spinGraph S) γ p (pullback S (earlier 0 P))
    (palmWeight S γ) (palmWeight S γ) = (_ - _) - _
  rw [chargeexact _ _ _ _ _ _ hγ hn]
  rw [eq_sub_iff_add_eq]
  congr 1
  simp only [palmWeight,Charges.star,one_div,sq]

theorem cost_bounds (hγ : 0 ≤ γ) (hs : Summable (G γ)) (p : S) (hp : p.val = 0)
    (F : Set Site) :
    0 ≤ testedCost γ F (Charges.star γ) S ∧ testedCost γ F (Charges.star γ) S ≤ 1 := by
  have hh := star_nonneg hγ hs
  have hn (x : Site) := mul_nonneg (hh x) (finiteCost_bounds hγ hs F p hp x).1
  have hu (x : Site) : Charges.star γ x * finiteCost γ F S x ≤ 1 / chi γ * G γ x :=
    mul_le_mul_of_nonneg_left (finiteCost_bounds hγ hs F p hp x).2 (hh x)
  have hv := hs.mul_left (1 / chi γ)
  refine ⟨tsum_nonneg hn,(Summable.of_nonneg_of_le hn hu hv).tsum_le_tsum hu hv |>.trans_eq ?_⟩
  rw [tsum_mul_left,← chi,one_div,inv_mul_cancel₀ (chi_pos hγ hs).ne']

theorem old_limit (hγ : 0 ≤ γ) (hs : Summable (G γ)) :
    Tendsto (fun S => ∑' P, palmLaw γ 0 P *
      (testedCost γ (earlier 0 P) (Charges.star γ) S - (chi γ)⁻¹^2)) atTop
      (𝓝 (g γ - (chi γ)⁻¹^2)) := by
  let f := fun (S : Finset Site) (P : Finset Site) =>
    palmLaw γ 0 P * (testedCost γ (earlier 0 P) (Charges.star γ) S - (chi γ)⁻¹^2)
  let Z := (chi γ)⁻¹^2
  let W := Cylinder.palmWeights hγ hs 0
  have he : W.avg (fun P => starCharge γ P 0 - Z) = g γ - Z := by
    have hb (P) : |starCharge γ P 0| ≤ 1 :=
      (abs_of_nonneg (starCharge_bounds hγ hs P 0).1).trans_le (starCharge_bounds hγ hs P 0).2
    rw [W.avg_sub hb (g := fun _ => Z) (N := |Z|) (fun _ => le_rfl),W.avg_const,g_charge hγ hs]
    rfl
  rw [← he]
  apply tendsto_tsum_of_dominated_convergence (f := f) ((palmLaw_summable hγ hs 0).mul_right (1+|Z|))
    (fun P => ((starCost_tendsto hγ hs P).sub_const Z).const_mul (palmLaw γ 0 P))
  filter_upwards [eventually_site 0] with S h0 P
  obtain ⟨hn,hu⟩ := cost_bounds hγ hs (⟨0,h0⟩ : S) rfl (earlier 0 P)
  rw [Real.norm_eq_abs,show f S P = _ from rfl,abs_mul,abs_of_nonneg (palmLaw_nonneg hγ 0 P)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add ((abs_of_nonneg hn).trans_le hu) le_rfl)) (palmLaw_nonneg hγ 0 P)

end
end IsingLattice.Gest
