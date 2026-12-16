import Ising4D.formal.DensityEstimate

/-!
# Conditional spatial and thermal conclusions via the spectral bubble

Only estimates on endpoint laws remain on the spatial side of the
implication. The product-law cubic integral, its ultraviolet tail and
the logarithmic bubble clock have been evaluated for the actual lattice
observables. The positive disconnection amplitude in bubble time is an
additional hypothesis of the susceptibility conclusion.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Endpoint Thermal FreeEndpoint
open scoped Topology Real

variable {I K D M E F : ℝ}

def width (t : ℝ) := T t ^ ((1:ℝ)/160)

theorem width_atTop : Tendsto width (𝓝[>] 0) atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/160)).comp T_atTop

theorem width_scale {t : ℝ} (ht : 0 ≤ T t) : width t ^ 10 = scale t := by
  rw [width,scale,←Real.rpow_mul_natCast ht]
  norm_num

theorem width_rate {t : ℝ} (ht : 0 ≤ T t) (C : ℝ) :
    C / width t ^ 2 = C * T t ^ (-((1:ℝ)/80)) := by
  rw [width,←Real.rpow_mul_natCast ht,Real.rpow_neg ht,div_eq_mul_inv]
  norm_num

/-- Only the pointwise spin envelope and the small-frequency match
are used in the cubic integral estimate. -/
theorem product_rate (hir : InfraredMajorant betaC I) (hD : 0 < D)
    (hM : 0 ≤ M) (hm : Match D M) :
    Rate (fun t => productSlope (betaC-t)) (bubbleCoeff D) (1/80) := by
  have hi := zero_le_one.trans (hir.one_le critical_point_bounds.1.le)
  have hv := cellVolume_pos
  have hh := highCoeff_nonneg hi
  have hb := modelBudget_nonneg hD hM
  refine ⟨(2/cellVolume)*(highCoeff I + modelBudget D M),by positivity,?_⟩
  filter_upwards [hm,scale_chi,eventual_logSize_lower ordered_nonempty,
    scale_atTop.eventually_ge_atTop (1/π),width_atTop.eventually_ge_atTop 1]
    with t hmatch hr he hp hw
  have ht := zero_le_one.trans he.2.2.1
  have hβ := sub_pos.mpr he.2.1
  have hs := summable_of_lt_betaC hβ.le (sub_lt_self _ he.1)
  have hI := hir.lower hβ.le (sub_le_self _ he.1.le)
  rw [←width_rate ht]
  apply product_error hβ.le hs hI hD hM hw
  · rw [width_scale ht,mul_comm]
    exact (div_le_iff₀ Real.pi_pos).mp hp
  · rw [width_scale ht]
    exact hr.2.2
  · rw [width_scale ht]
    exact hmatch

theorem spectral_bubble (hir : InfraredMajorant betaC I) (hD : 0 < D)
    (hM : 0 ≤ M) (hm : Match D M) (hF : 0 ≤ F) (hf : BubbleClip F) :
    Rate bubbleRatio (bubbleCoeff D) (1/80) := by
  have h := rate_of_product hir hF hf (by norm_num : (0:ℝ)<1/80) (product_rate hir hD hM hm)
  rwa [min_eq_left (by norm_num : (1:ℝ)/80 ≤ 1/4)] at h

/-- Three classes of input. PowerCuts controls the second and
sixteenth moments. CosineEstimate is used on the matching ball.
BubbleClip compares one bounded test in the exact bubble derivative. -/
theorem bubble_of_cuts (i : Fin 4) (h : PowerCuts i I K) (hE : 0 ≤ E) (he : CosineEstimate E)
    (hF : 0 ≤ F) (hf : BubbleClip F) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
      0 < bubbleCoeff D ∧ Rate bubbleRatio (bubbleCoeff D) (1/80) := by
  obtain ⟨D,M,hD,hM,hd,hm⟩ := match_of_cuts i h hE he
  exact ⟨D,hD,hd,bubbleCoeff_pos hD,spectral_bubble h.critical hD hM hm hF hf⟩

/-- Conditional reduction at the original nearest-neighbour critical
point. The q hypothesis is on the infimum of actual local disconnection
probabilities in a fixed signed direction. -/
theorem quantitative_main_of_spectral {e : Site} (he : l1 e = 1) (i : Fin 4)
    (h : PowerCuts i I K) (hE : 0 ≤ E) (hcos : CosineEstimate E)
    (hF : 0 ≤ F) (hf : BubbleClip F) {Q δ : ℝ} (hQ : 0 < Q) (hδ : 0 < δ)
    (hq : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t in 𝓝[>] 0,
      |qInfinity (betaC-t) e * B t ^ ((1 : ℝ)/3) - Q| ≤ L * B t ^ (-δ)) :
    ∃ D, let A := amplitude (bubbleCoeff D) Q
         let r := min (1/2) (min δ (min (1/80) 1))
         0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
           Rate bubbleRatio (bubbleCoeff D) (1/80) ∧
           MainLaw ∧ 0 < A ∧ 0 < r ∧
           Rate (fun t => deriv thermalInverse t * T t ^ ((1 : ℝ)/3)) A⁻¹ r ∧
           Rate scaledChi A r ∧ Rate scaledLength (Real.sqrt (D*A/2)) r := by
  obtain ⟨D,hD,hd,hb,hB⟩ := bubble_of_cuts i h hE hcos hF hf
  exact ⟨D,hD,hd,hB,quantitative_main_of_rates ordered_nonempty i hb hQ hD hδ (by norm_num)
    (by norm_num) hB (fixed_bubble_rate he hq) hd⟩

end
end IsingLattice.Spectral
