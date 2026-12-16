import Ising4D.formal.PalmLocalStar
import Ising4D.formal.GridInner

/-!
# Independent changes of actual current laws on bounded joint tests

The product test may read both observations in an arbitrary measurable
way. Four independent one-current changes cost the sum of the four
errors. All four laws have total mass one at their common root.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {β θ H K δ η ε σ : ℝ} {L R U M : ℕ} {o : Site}

open Modified

variable {A B E F : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ ν : Measure A} {ρ τ : Measure B} {X : A → E} {Y : B → F}

def TestGap (μ ν : Measure A) (X : A → E) (δ : ℝ) : Prop :=
  ∀ f : A → ℝ, Measurable f → (∀ x y, X x = X y → f x = f y) →
    (∀ x, |f x| ≤ 1) → |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ δ

theorem integral_unit_bound (μ : Measure A) [IsProbabilityMeasure μ] (f : A → ℝ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ| ≤ 1 := by
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono (bounded_integrable hf hb).abs (integrable_const (1:ℝ)) hb).trans
  simp

theorem TestGap.prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]
    (h : TestGap μ ν X δ) (k : TestGap ρ τ Y η) :
    TestGap (μ.prod ρ) (ν.prod τ) (Prod.map X Y) (δ+η) := by
  intro f hf hv hb
  apply (abs_sub_le _ (∫ p, f p ∂ν.prod ρ) _).trans
  apply add_le_add
  · rw [integral_prod f (bounded_integrable hf hb),integral_prod f (bounded_integrable hf hb)]
    apply h _ hf.stronglyMeasurable.integral_prod_right'.measurable
    · exact fun x y hxy => integral_congr_ae (ae_of_all _ fun p =>
        hv (x,p) (y,p) (Prod.ext hxy rfl))
    · exact fun x => integral_unit_bound _ _ (hf.comp (measurable_const.prodMk measurable_id))
        (fun p => hb (x,p))
  · rw [integral_prod_symm f (bounded_integrable hf hb),
      integral_prod_symm f (bounded_integrable hf hb)]
    apply k _ hf.stronglyMeasurable.integral_prod_left'.measurable
    · exact fun x y hxy => integral_congr_ae (ae_of_all _ fun p =>
        hv (p,x) (p,y) (Prod.ext rfl hxy))
    · exact fun y => integral_unit_bound _ _ (hf.comp (measurable_id.prodMk measurable_const))
        (fun p => hb (p,y))

theorem localRead_agree (o : Site) (U : ℕ) (n k : Counts Edge)
    (h : ∀ e, Grid.innerSide o U e → n e = k e) :
    localRead o U n = localRead o U k := by
  funext e
  apply h e.val
  have hh := (mem_bonds.mp (mem_window.mp e.property)).1.1
  obtain ⟨z,hz,he⟩ := mem_map.mp hh
  change maxRadius (e.val.val.1-o) ≤ U
  rw [← he,shift_apply,add_sub_cancel_right]
  exact maxRadius_le.mpr hz

theorem arm_gap {h : Site → ℝ} {c C : ℝ} (hc : 0 < c)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (ha : Grid.Admissible β o M c C h)
    (hq : Grid.Comparison β o h U U M δ) :
    TestGap (draw β o h) (starCurrent β o) (localRead o U) δ := by
  intro f hf hv hb
  simpa only [one_mul] using hq.inner hβ hs (ha.row hβ hs o) (ha.unit hβ hs hc)
    f hf (fun n k he => hv n k (localRead_agree o U n k he)) hb

theorem localLow_compare (hβ : 0 ≤ β) (hs : Summable (G β))
    {a b c d : Measure (Counts Edge)}
    [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    [IsProbabilityMeasure c] [IsProbabilityMeasure d]
    (ha : TestGap a (starCurrent β o) (localRead o U) δ)
    (hb : TestGap b (starCurrent β o) (localRead o U) δ)
    (hc : TestGap c (starCurrent β o) (localRead o U) δ)
    (hd : TestGap d (starCurrent β o) (localRead o U) δ) (R : ℕ) (u : ℝ) :
    (quadMeasure a b c d).real (localLow o U R u) ≤
      (starQuad β o).real (localLow o U R u) + 4*δ := by
  letI := starCurrent_isProbability hβ hs o
  let W := localLow o U R u
  have hm : MeasurableSet W := localLow_measurable _ _ _ _
  have he := (ha.prod hb).prod (hc.prod hd)
  have hh := he (W.indicator 1) (measurable_const.indicator hm) (by
    intro p q h
    have heq := count_read o U R p q (congrArg Prod.fst (congrArg Prod.fst h))
      (congrArg Prod.snd (congrArg Prod.fst h)) (congrArg Prod.fst (congrArg Prod.snd h))
      (congrArg Prod.snd (congrArg Prod.snd h))
    simp only [W,Set.indicator,Pi.one_apply,localLow,Set.mem_setOf_eq,heq])
    (fun p => by by_cases hp : p ∈ W <;> simp [hp])
  rw [integral_indicator_one hm,integral_indicator_one hm] at hh
  unfold quadMeasure starQuad
  unfold quadMeasure
  unfold W at hh
  linarith only [(abs_le.mp hh).2]


end
end IsingLattice.Cylinder
