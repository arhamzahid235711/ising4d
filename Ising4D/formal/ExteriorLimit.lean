import Ising4D.formal.ExteriorMean
import Ising4D.formal.GestQExterior

/-!
# Passing the two exterior comparisons to the free lattice

First fix the window and both shifted sites. The pointwise comparison
uses the true free susceptibility even in a finite box. For the second
comparison subtract the finite depleted probability under the same
Palm average, then pass to the free limit at fixed exterior holes.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Narrow PalmEstimate Depleted Cylinder Charges
open scoped Classical Topology

variable {t s K W : ℝ}

theorem times_relative (hB : 0 < B t) (h : K * B t * relative t ≤ √(B t)) :
    K * relative t ≤ (√(B t))⁻¹ := by
  have hh := sqrt_pos.mpr hB
  refine le_of_mul_le_mul_right ?_ hB
  rw [show (√(B t))⁻¹ * B t = √(B t) by
    conv_lhs => rhs; rw [← Real.sq_sqrt hB.le]
    field_simp]
  rwa [mul_right_comm]

/-- The relative thermal response at arbitrary displaced sites. -/
theorem q_free :
    ∃ C, 0 < C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ a b : Site, maxRadius a ≤ radius 350 t → maxRadius b ≤ radius 350 t →
        radius 350 t ≤ maxRadius (a-b) →
        |V s/V t - (1 - freeInteraction (betaC-s) a b ∅)| ≤ C*(√(B t))⁻¹ := by
  obtain ⟨K,hK,hq⟩ := Gest.q_exterior
  obtain ⟨D,hD,hd⟩ := Gest.shifted
  refine ⟨1+D,by positivity,?_⟩
  filter_upwards [hq,hd,price_region,price_time,relative_sqrt K]
    with t hu hv hr htime he s hs a b ha hb hab
  obtain ⟨hγ,_,hg⟩ := (hr s hs).cut.subcritical
  have hδ := times_relative (zero_lt_one.trans_le (htime s hs).large) he
  have hf := apart_tendsto hγ hg a b ∅
  rw [freeApart,freeRow_empty hγ hg a,freeRow_empty hγ hg b,one_mul] at hf
  apply le_of_tendsto ((tendsto_const_nhds (x := V s/V t)).sub hf).abs
  filter_upwards [hu s hs.1 hs.2.1,hv s hs,eventually_site a,eventually_site b]
    with S hS hW ha' hb'
  have hh := (hS ⟨a,ha'⟩ ⟨b,hb'⟩ ha hb).trans hδ
  have hv' := hW.bare ⟨a,ha'⟩ ⟨b,hb'⟩ ha hb hab
  rw [survive_empty,add_mul,one_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hh hv')

def QuarticExterior (K : ℝ) (t s : ℝ) :=
  ∀ (hγ : 0 ≤ betaC-s) (hg : Summable (G (betaC-s))),
  ∀ᶠ S : Finset Site in atTop, ∀ a b : S,
    maxRadius a.val ≤ radius 350 t → maxRadius b.val ≤ radius 350 t →
    |g (betaC-s) - windowPrice t s * (palmWeights hγ hg 0).avg
      (fun Q => Gest.exterior S (betaC-s) (retain 0 ↑(box (radius 330 t)) Q) a b (Gest.wall t))| ≤
      K*(√(B t))⁻¹ / B t

theorem g_free_of_exterior (hK : 0 ≤ K) (hW : 0 ≤ W) :
    ∃ C, 0 < C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      QuarticExterior K t s → windowPrice t s ≤ W / B t →
      ∀ a b : Site, maxRadius a ≤ radius 350 t → maxRadius b ≤ radius 350 t →
        radius 350 t ≤ maxRadius (a-b) →
        |g (betaC-s) - windowPrice t s * survivor t s a b| ≤ C*(√(B t))⁻¹ / B t := by
  obtain ⟨D,hD,hd⟩ := Gest.shifted
  refine ⟨K + W*(D+1) + 1,by positivity,?_⟩
  filter_upwards [hd,price_region,price_time,Gest.maskPrice_mean]
    with t hv hr htime he s hs hu hw a b ha hb hab
  obtain ⟨hγ,_,hg⟩ := (hr s hs).cut.subcritical
  have hB := zero_lt_one.trans_le (htime s hs).large
  have hnon := (hr s hs).price_nonneg
  have hf := (Gest.earlierPrice_tendsto t hγ hg a b).const_mul (windowPrice t s)
  apply le_of_tendsto ((tendsto_const_nhds (x := g (betaC-s))).sub hf).abs
  filter_upwards [hu hγ hg,hv s hs,eventually_site a,eventually_site b]
    with S hS hW' ha' hb'
  have hh := hS ⟨a,ha'⟩ ⟨b,hb'⟩ ha hb
  have hv' := hW'.masked hγ hg ⟨a,ha'⟩ ⟨b,hb'⟩ ha hb hab (he s hs a b hγ hg)
  have ht := mul_le_mul hw hv' (abs_nonneg _) (div_nonneg hW hB.le)
  rw [← abs_of_nonneg hnon,← abs_mul,mul_sub] at ht
  refine (abs_sub_le _ _ _).trans ((add_le_add hh ht).trans ?_)
  calc
    _ = (K + W*(D+1)) * (√(B t))⁻¹ / B t := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) hB.le

end
end IsingLattice.Thermal.Physical
