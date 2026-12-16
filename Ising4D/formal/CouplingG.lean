import Ising4D.formal.OrdinaryResponse
import Ising4D.formal.StarLaw

/-!
# The integrated fourth-order interaction in the original lattice model

The unnormalised same-component mass is denoted I. Summing both
endpoints and dividing by χ² gives the connection probability under
the two independent starred source currents. Summing the displacement
and dividing once more by χ² gives the coupling g of eq. (gdef).
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

def I (β : ℝ) (a x b y : Site) : ℝ :=
  freeCorr β (pair a x) * freeCorr β (pair b y) - J β a x b y

def g (β : ℝ) : ℝ :=
  (∑' b, Depleted.freeInteraction β 0 b ∅) / (chi β)^2

variable {β : ℝ}

theorem I_nonneg (hβ : 0 ≤ β) (a x b y : Site) : 0 ≤ I β a x b y := by
  rw [I,freeCorr_pair hβ,freeCorr_pair hβ]
  exact sub_nonneg.mpr (J_le hβ _ _ _ _)

theorem I_le (hβ : 0 ≤ β) (a x b y : Site) : I β a x b y ≤ G β (x-a) * G β (y-b) := by
  rw [I,freeCorr_pair hβ,freeCorr_pair hβ]
  exact sub_le_self _ (J_nonneg hβ _ _ _ _)

theorem I_cumulant (β : ℝ) (a x b y : Site) :
    I β a x b y = -(freeCorr β (pair a x + pair b y) -
      freeCorr β (pair a x) * freeCorr β (pair b y) -
      freeCorr β (pair a b) * freeCorr β (pair x y) -
      freeCorr β (pair a y) * freeCorr β (pair b x)) / 2 := by
  unfold I J
  ring

theorem interaction_tendsto (hβ : 0 ≤ β) (a x b y : Site) :
    Tendsto (fun S => interaction (graph S) (fun _ => β) a x b y) atTop
      (𝓝 (I β a x b y)) := by
  refine (((finiteCorr_tendsto hβ (pair a x)).mul (finiteCorr_tendsto hβ (pair b y))).sub
    (disconnection_tendsto hβ a x b y)).congr fun S => ?_
  exact (eq_sub_of_add_eq (interaction_add_disconnection (graph S) _ a x b y)).symm

theorem I_pair_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) :
    Summable (fun p : Site × Site => I β a p.1 b p.2) :=
  Summable.of_nonneg_of_le (fun _ => I_nonneg hβ _ _ _ _) (fun _ => I_le hβ _ _ _ _)
    (AG.mass_majorant hs a b)

theorem I_pair_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) :
    ∑' p : Site × Site, I β a p.1 b p.2 =
      Depleted.freeInteraction β a b ∅ * (chi β)^2 := by
  have hj : Summable (fun p : Site × Site => J β a p.1 b p.2) :=
    Summable.of_nonneg_of_le (fun _ => J_nonneg hβ _ _ _ _) (fun _ => J_le hβ _ _ _ _)
      (AG.mass_majorant hs a b)
  have hm := hasSum_real_mul (G_row_summable hs a).hasSum (G_row_summable hs b).hasSum
  rw [G_row_tsum,G_row_tsum] at hm
  have he := Depleted.freeApart_empty hβ hs a b
  rw [Depleted.freeApart,Depleted.freeRow_empty hβ hs,Depleted.freeRow_empty hβ hs,
    one_mul] at he
  have hp := chi_pos hβ hs
  have he' : Depleted.freeInteraction β a b ∅ =
      1 - (1 / chi β) * (1 / chi β) * ∑' p : Site × Site, J β a p.1 b p.2 :=
    by rw [← he,sub_sub_cancel]
  simp only [I,freeCorr_pair hβ]
  rw [hm.summable.tsum_sub hj,hm.tsum_eq,he']
  have hh : 1 / chi β * (1 / chi β) * (chi β)^2 = 1 := by field_simp; ring
  rw [sub_mul,one_mul,mul_right_comm _ _ ((chi β)^2),hh,one_mul,sq]

theorem freeInteraction_eq (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) :
    Depleted.freeInteraction β a b ∅ =
      (∑' p : Site × Site, I β a p.1 b p.2) / (chi β)^2 :=
  (eq_div_iff (sq_pos_of_pos (chi_pos hβ hs)).ne').mpr (I_pair_sum hβ hs a b).symm

theorem I_triple_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    Summable (fun p : Site × Site × Site => I β a p.2.1 p.1 p.2.2) := by
  refine (summable_prod_of_nonneg (fun _ => I_nonneg hβ _ _ _ _)).mpr ⟨?_,?_⟩
  · exact fun b => I_pair_summable hβ hs a b
  · simp only [I_pair_sum hβ hs]
    exact (Depleted.freeInteraction_summable hβ hs a).mul_right _

/-- The manuscript's triple order is x,b,y. -/
def swapTriple : (Site × Site × Site) ≃ (Site × Site × Site) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem I_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    Summable (fun p : Site × Site × Site => I β a p.1 p.2.1 p.2.2) :=
  swapTriple.summable_iff.mpr (I_triple_summable hβ hs a)

theorem g_eq (hβ : 0 ≤ β) (hs : Summable (G β)) :
    g β = (∑' p : Site × Site × Site, I β 0 p.1 p.2.1 p.2.2) / (chi β)^4 := by
  have he : (∑' p : Site × Site × Site, I β 0 p.2.1 p.1 p.2.2) =
      ∑' p : Site × Site × Site, I β 0 p.1 p.2.1 p.2.2 :=
    swapTriple.tsum_eq (fun p : Site × Site × Site => I β 0 p.1 p.2.1 p.2.2)
  rw [← he,(I_triple_summable hβ hs 0).tsum_prod]
  simp only [I_pair_sum hβ hs,tsum_mul_right,g]
  have hp := chi_pos hβ hs
  field_simp
  ring

theorem g_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) : 0 ≤ g β :=
  div_nonneg (tsum_nonneg (fun _ => (Depleted.freeInteraction_bounds hβ hs _ _ _).1))
    (sq_nonneg _)

theorem g_le_one (hβ : 0 ≤ β) (hs : Summable (G β)) : g β ≤ 1 :=
  (div_le_one (sq_pos_of_pos (chi_pos hβ hs))).mpr (Depleted.freeInteraction_tsum_le hβ hs 0)

namespace Cylinder

theorem measure_interaction (hβ : 0 ≤ β) (hs : Summable (G β)) (a x b y : Site) :
    ((measure β (pair a x)).prod (measure β (pair b y))) (avoid a b)ᶜ =
      ENNReal.ofReal (I β a x b y) := by
  rw [measure_compl (avoid_measurable a b) (measure_ne_top _ _),measure_avoid hβ hs,
    ← Set.univ_prod_univ,Measure.prod_prod,measure_total hβ,measure_total hβ,
    I,ENNReal.ofReal_sub _ (J_nonneg hβ a x b y),ENNReal.ofReal_mul (freeCorr_nonneg hβ _)]

theorem star_interaction (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) :
    ((starCurrent β a).prod (starCurrent β b)) (avoid a b)ᶜ =
      ENNReal.ofReal (Depleted.freeInteraction β a b ∅) := by
  rw [star_pair_apply hβ hs _ _ _ (avoid_measurable a b).compl,freeInteraction_eq hβ hs,
    ENNReal.ofReal_div_of_pos (sq_pos_of_pos (chi_pos hβ hs)),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => I_nonneg hβ _ _ _ _) (I_pair_summable hβ hs a b)]
  exact congrArg (· / _) (tsum_congr fun _ => measure_interaction hβ hs _ _ _ _)

theorem star_hit_total (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ∑' b, ((starCurrent β 0).prod (starCurrent β b)) (avoid 0 b)ᶜ =
      ENNReal.ofReal (chi β)^2 * ENNReal.ofReal (g β) := by
  simp_rw [star_interaction hβ hs]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Depleted.freeInteraction_bounds hβ hs _ _ _).1)
    (Depleted.freeInteraction_summable hβ hs 0),← ENNReal.ofReal_pow (chi_pos hβ hs).le,
    ← ENNReal.ofReal_mul (sq_nonneg _),g,mul_div_cancel₀ _ (sq_pos_of_pos (chi_pos hβ hs)).ne']

end Cylinder
end
end IsingLattice
