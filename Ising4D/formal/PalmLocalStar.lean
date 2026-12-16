import Ising4D.formal.PalmLocalCount

/-!
# The local lower tail for the four starred arms

Restore the full component observation outside a union of two
missed-connection events. Their probabilities are charged on the
unconditioned product, before selecting any particular component.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {β θ H K δ η ε σ : ℝ} {L R U M : ℕ} {o : Site}

open PalmEstimate

def quadMeasure (a b c d : Measure (Counts Edge)) : Measure FourCurrents :=
  (a.prod b).prod (c.prod d)

def starQuad (β : ℝ) (o : Site) :=
  quadMeasure (starCurrent β o) (starCurrent β o) (starCurrent β o) (starCurrent β o)

def pairSets (o : Site) (W : Set PalmPair) :=
  eventFamily W (fun P => componentEvent o P.1 ×ˢ componentEvent o P.2)

theorem pairSets_measurable (o : Site) (W : Set PalmPair) :
    MeasurableSet (pairSets o W) :=
  eventFamily_measurable _ _ fun P =>
    (componentEvent_measurable _ P.1).prod (componentEvent_measurable _ P.2)

theorem pairSets_total (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    ∀ᵐ p ∂starQuad β o, p ∈ pairSets o Set.univ := by
  letI := starCurrent_isProbability hβ hs o
  have hp : IsProbabilityMeasure (starQuad β o) := by unfold starQuad quadMeasure; infer_instance
  have hu : starQuad β o (pairSets o Set.univ) = 1 := by
    simpa only [Set.mem_univ,if_true,mul_one,(commonLaw_mass hβ hs o).tsum_eq,ENNReal.ofReal_one]
      using star_common_family hβ hs o Set.univ
  rw [ae_iff]
  change starQuad β o (pairSets o Set.univ)ᶜ = 0
  rw [measure_compl (pairSets_measurable _ _) (by rw [hu]; simp),hu,measure_univ,tsub_self]

theorem starQuad_low (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (L : ℕ) (u : ℝ) :
    (starQuad β o).real (pairSets o {P | commonCount (nearBox o L) P ≤ u}) =
      small β (box L) u := by
  have he := rooted_counts hβ o (box L) (fun _ x => below u x)
  have hg : 0 ≤ small β (box L) u := (small_bounds hβ hs _ _).1
  have hw : starQuad β o (pairSets o {P | commonCount (nearBox o L) P ≤ u}) =
      ENNReal.ofReal (small β (box L) u) := by
    apply (star_common_family hβ hs o {P | commonCount (nearBox o L) P ≤ u}).trans
    exact congrArg ENNReal.ofReal he
  rw [measureReal_def,hw,ENNReal.toReal_ofReal hg]

theorem localLow_star_le (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (u : ℝ)
    (hL : L ≤ R) (he : 0 ≤ ε)
    (hm : (starCurrent β 0).prod (starCurrent β 0) (globalMiss (box L) (box U)) ≤
      ENNReal.ofReal ε) :
    (starQuad β o).real (localLow o U R u) ≤ small β (box L) u + 2*ε := by
  let ν := starCurrent β o
  let μ := ν.prod ν
  let E := rootMiss o (nearBox o L) (nearBox o U)
  let W := pairSets o {P | commonCount (nearBox o L) P ≤ u}
  let Y : Set FourCurrents := (E ×ˢ Set.univ) ∪ (Set.univ ×ˢ E)
  letI : IsProbabilityMeasure ν := starCurrent_isProbability hβ hs o
  have hy : (μ.prod μ).real Y ≤ 2*ε := by
    have hq : μ.real E ≤ ε := by
      apply le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((rootMiss_shift hβ hs o (box L) (box U)).le.trans hm))
      exact (ENNReal.toReal_ofReal he).le
    apply (measureReal_union_le _ _).trans
    rw [measureReal_prod_prod,measureReal_prod_prod,measureReal_univ_eq_one,mul_one,one_mul]
    exact (add_le_add hq hq).trans_eq (two_mul _).symm
  have hi : localLow o U R u ≤ᵐ[μ.prod μ] (W ∪ Y : Set FourCurrents) := by
    filter_upwards [pairSets_total hβ hs o] with p hp
    intro hv
    obtain ⟨P,_,hP⟩ := hp
    by_cases h₁ : p.1 ∈ E
    · exact Or.inr (Or.inl ⟨h₁,trivial⟩)
    by_cases h₂ : p.2 ∈ E
    · exact Or.inr (Or.inr ⟨trivial,h₂⟩)
    exact Or.inl ⟨P,(count_inside o hL U p P hP h₁ h₂).trans hv,hP⟩
  have hb := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hi)
  apply hb.trans
  exact (measureReal_union_le _ _).trans
    (add_le_add (starQuad_low hβ hs o L u).le hy)

theorem localLow_star (hp : PathScales θ H K δ L U) (hδ : 0 ≤ δ)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (ht : β ≤ θ) (o : Site) (u : ℝ)
    (hL : L ≤ R) (hU : L ≤ U) :
    (starQuad β o).real (localLow o U R u) ≤
      small β (box L) u + 2*(δ*pathProfile L U) :=
  localLow_star_le hβ hs o u hL (by unfold pathProfile; positivity)
    (PathScales_miss hp hU hβ hs ht)


end
end IsingLattice.Cylinder
