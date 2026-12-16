import Ising4D.formal.SingleSize

/-!
# The marked endpoint probability

Keep the chosen endpoint X as an explicit random variable when
testing whether a bond separates X from the root. This event may
depend jointly on X and the two currents. Zero endpoint weights
never require a conditional probability.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent MeasureTheory
open scoped Topology ENNReal Classical

variable {β : ℝ}

abbrev MarkedSpace := Site × Counts Edge × Counts Edge

def markedStar (β : ℝ) (a : Site) : Measure MarkedSpace :=
  (ENNReal.ofReal (chi β))⁻¹ • Measure.sum fun x : Site =>
    ((measure β (pair a x)).prod (measure β 0)).map (Prod.mk x)

theorem markedStar_apply (β : ℝ) (a : Site) (U : Set MarkedSpace) (hU : MeasurableSet U) :
    markedStar β a U = (∑' x,
      ((measure β (pair a x)).prod (measure β 0)) (Prod.mk x ⁻¹' U)) / ENNReal.ofReal (chi β) := by
  rw [markedStar,Measure.smul_apply,Measure.sum_apply_of_countable,smul_eq_mul,div_eq_mul_inv,mul_comm]
  exact congrArg (· * _) (tsum_congr fun x => Measure.map_apply measurable_prodMk_left hU)

theorem markedStar_joint (hβ : 0 ≤ β) (a : Site) (X : Set Site) (U V : Set (Counts Edge))
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    markedStar β a (X ×ˢ U ×ˢ V) =
      (∑' x, if x ∈ X then ENNReal.ofReal (G β (x-a)) * probability β (pair a x) U *
        measure β 0 V else 0) / ENNReal.ofReal (chi β) := by
  rw [markedStar_apply β a _ ((Set.to_countable X).measurableSet.prod (hU.prod hV))]
  refine congrArg (· / _) (tsum_congr fun x => ?_)
  by_cases hx : x ∈ X
  · have he : Prod.mk x ⁻¹' (X ×ˢ U ×ˢ V) = U ×ˢ V := by ext; simp [hx]
    have ht : (ENNReal.ofReal (freeCorr β (pair a x)) • probability β (pair a x)) U =
        measure β (pair a x) U := by rw [measure_as_probability hβ]
    rw [Measure.smul_apply,smul_eq_mul] at ht
    rw [if_pos hx,he,Measure.prod_prod,← freeCorr_pair hβ,ht]
  · have he : Prod.mk x ⁻¹' (X ×ˢ U ×ˢ V) = ∅ := by ext; simp [hx]
    rw [if_neg hx,he,measure_empty]

theorem markedStar_probability (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    IsProbabilityMeasure (markedStar β a) := by
  constructor
  rw [markedStar_apply β a Set.univ MeasurableSet.univ]
  have ht (x : Site) : ((measure β (pair a x)).prod (measure β 0)) (Prod.mk x ⁻¹' Set.univ) =
      measure β (pair a x) Set.univ := by
    rw [Set.preimage_univ,← Set.univ_prod_univ,Measure.prod_prod,measure_total hβ 0,
      freeCorr_zero hβ,ENNReal.ofReal_one,mul_one]
  simp_rw [ht]
  have h := terminalSum_total hβ hs a
  rw [terminalSum,Measure.sum_apply_of_countable] at h
  rw [h,ENNReal.div_self (ENNReal.ofReal_pos.mpr (chi_pos hβ hs)).ne' ENNReal.ofReal_ne_top]

def markedBridge (e : Edge) (a u v : Site) (R : ℕ → Prop) : Set MarkedSpace :=
  {p | p.2 ∈ bridgeEvent e a p.1 u v R}

theorem markedBridge_measurable (e : Edge) (a u v : Site) (R : ℕ → Prop) :
    MeasurableSet (markedBridge e a u v R) := by
  have he : markedBridge e a u v R = ⋃ x, {x} ×ˢ bridgeEvent e a x u v R := by
    ext p
    simp [markedBridge]
  rw [he]
  exact MeasurableSet.iUnion fun x => (MeasurableSet.singleton x).prod
    (bridgeEvent_measurable _ _ _ _ _ _)

theorem markedBridge_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Edge) (a u v : Site)
    (R : ℕ → Prop) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ((measure β (pair a x)).prod (measure β 0)).real (bridgeEvent e a x u v R) =
      c * J β a u v x) :
    markedStar β a (markedBridge e a u v R) =
      ENNReal.ofReal (c / chi β * ∑' x, J β a u v x) := by
  have ht : Summable (fun x => J β a u v x) :=
    Summable.of_nonneg_of_le (fun _ => J_nonneg hβ _ _ _ _)
      (fun _ => J_le hβ _ _ _ _) ((G_row_summable hs v).mul_left (G β (u-a)))
  rw [markedStar_apply β a _ (markedBridge_measurable _ _ _ _ _),
    div_mul_eq_mul_div,← tsum_mul_left,ENNReal.ofReal_div_of_pos (chi_pos hβ hs),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hc (J_nonneg hβ _ _ _ _)) (ht.mul_left c)]
  refine congrArg (· / _) (tsum_congr fun x => ?_)
  rw [← h x,ofReal_measureReal (measure_ne_top _ _)]
  rfl

/-- Eq. (onepiv) for the actual weighted endpoint, including the
possibility of odd counts greater than one. -/
theorem onepiv (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Edge) (a u v : Site)
    (ho : Oriented latticeGraph e u v) :
    markedStar β a (markedBridge e a u v (0 < ·)) =
      ENNReal.ofReal (Real.sinh β * Real.cosh β / chi β * ∑' x, J β a u v x) :=
  markedBridge_sum hβ hs e a u v _ (mark_factor_nonneg hβ)
    (fun x => support_bridge hβ hs e a x u v ho)

theorem onepiv_unit (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Edge) (a u v : Site)
    (ho : Oriented latticeGraph e u v) :
    markedStar β a (markedBridge e a u v (· = 1)) =
      ENNReal.ofReal (β / chi β * ∑' x, J β a u v x) :=
  markedBridge_sum hβ hs e a u v _ hβ
    (fun x => one_bridge hβ hs e a x u v ho)

end
end IsingLattice.Cylinder
