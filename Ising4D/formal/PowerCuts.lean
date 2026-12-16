import Ising4D.formal.CutBridge
import Ising4D.formal.MomentLocal
import Ising4D.formal.RoughUpper

/-!
# Spatial amplitude from finite-cut hypotheses

The signed comparison uses the clipped square and the two cuts. Its
high-moment input needs only two one-sided estimates at the first
radius. The infrared constant I is fixed across the temperature tail.
All cut parameters and their error multipliers are retained explicitly.
-/

namespace IsingLattice.FreeEndpoint
noncomputable section
open Filter Endpoint Thermal
open scoped Topology

variable {I K : ℝ}

/-- K controls the rate of ε. The same early disconnection estimate
serves the signed and unbounded tests. All radii and the two reference
roots can depend on the temperature. -/
def PowerCuts (i : Fin 4) (I K : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, ∃ (ε : ℝ) (W : Windows) (B δ d : ℝ) (u v : Site),
    let β := betaC-t
    0 ≤ B ∧ 0 ≤ I ∧ InfraredMajorant β I ∧ Costs β B I ε δ d W ∧
    ε ≤ K * T t ^ (-(99:ℝ)/100) ∧ 1 ≤ W.n ∧
    maxRadius u ≤ W.n ∧ maxRadius v ≤ W.n ∧ u i = v i ∧
    (∀ x, maxRadius x ≤ W.n → ProductsAt β δ W x) ∧
    (∀ x, maxRadius x ≤ W.n → DetourAt β d W x) ∧
    (∀ e, l1 e = 1 → qR β e W.s ≤ (1+ε/2) * q β) ∧
    (∀ e, l1 e = 1 → PoweredAt i β e W.s (q β/40)) ∧
    MarkedAt β u v (clipSquare i (level i t)) (ε/4) (ε^2/2)

theorem PowerCuts.critical {i : Fin 4} (h : PowerCuts i I K) :
    InfraredMajorant betaC I := by
  intro v
  have hg := (G_tendsto_left critical_point_bounds.1 v).comp (gap_tendsto_left betaC)
  apply le_of_tendsto (hg.mul_const ((1 + (maxRadius v:ℝ))^2))
  filter_upwards [h] with t ht
  obtain ⟨_,_,_,_,_,_,_,_,_,hir,_⟩ := ht
  exact hir v

theorem PowerCuts.tests {i : Fin 4} (h : PowerCuts i I K) :
    PoweredEarly i ∧ ClippedEstimate i (27*K^2) := by
  have hk : Tendsto (fun t => K * T t ^ (-(99:ℝ)/100)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,neg_div] using
      (rpow_tendsto_zero (by norm_num : (0:ℝ) < 99/100)).const_mul K
  have hs := hk.eventually_lt_const (by norm_num : (0:ℝ) < 1/10)
  constructor
  · filter_upwards [h,hs,eventual_logSize_lower ordered_nonempty] with t ht hsmall he e hl
    obtain ⟨ε,W,B,δ,d,u,v,_,_,_,_,hε,_,_,_,_,_,_,hp,hpow,_⟩ := ht
    refine ⟨W.s,(hp e hl).trans ?_,hpow e hl⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hε,hsmall])
      (q_nonneg (sub_nonneg.mpr he.2.1.le))
  · apply clipped_rate i K
    filter_upwards [h,hs] with t ht hsmall
    obtain ⟨ε,W,B,δ,d,u,v,hB,hI,hIR,hc,hε,hn,hu,hv,huv,hp,hd,hq,_,hm⟩ := ht
    exact ⟨ε,hc.pos.le,hε,W,B,I,δ,d,u,v,hB,hI,hIR,hc,by linarith only [hε,hsmall],
      hn,hu,hv,huv,hp,hd,hq,hm⟩

theorem spatialD_of_cuts (i : Fin 4) (h : PowerCuts i I K) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) := by
  have hc := coarse_budget h.critical
  have hb := (coarse_upper h.critical).mono fun _ ht => ht.2.1
  exact spatialD_of_powered i (by positivity) (by positivity) hb h.tests.1 h.tests.2

theorem moment16_of_cuts (i : Fin 4) (h : PowerCuts i I K) :
    ∀ᶠ t in 𝓝[>] 0, m16 i (betaC-t) ≤ (productConst+1) * 2^8 * m2 i (betaC-t)^8 := by
  have hb := (coarse_upper h.critical).mono fun _ ht => ht.2.1
  exact moment_sixteen i (add_pos_of_nonneg_of_pos productConst_nonneg zero_lt_one) hb
    (mixed_upper i (mixed_of_powered i h.tests.1)) h.tests.2

/-- This conclusion is conditional on both bubble asymptotics. The
cut hypotheses suffice for the separate spatial and moment estimates
even without the asymptotics. -/
theorem quantitative_main_of_cuts {e : Site} (he : l1 e = 1) (i : Fin 4)
    (h : PowerCuts i I K) {b Q δ θ : ℝ} (hb : 0 < b) (hQ : 0 < Q) (hδ : 0 < δ) (hθ : 0 < θ)
    (hB : Rate bubbleRatio b θ)
    (hq : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t in 𝓝[>] 0,
      |qInfinity (betaC-t) e * B t ^ ((1 : ℝ)/3) - Q| ≤ L * B t ^ (-δ)) :
    let A := amplitude b Q
    let r := min (1/2) (min δ (min θ 1))
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
      MainLaw ∧ 0 < A ∧ 0 < r ∧
      Rate (fun t => deriv thermalInverse t * T t ^ ((1 : ℝ)/3)) A⁻¹ r ∧
      Rate scaledChi A r ∧ Rate scaledLength (Real.sqrt (D*A/2)) r := by
  obtain ⟨D,hD,hd⟩ := spatialD_of_cuts i h
  exact ⟨D,hD,hd,quantitative_main_of_rates ordered_nonempty i hb hQ hD hδ hθ
    (by norm_num) hB (fixed_bubble_rate he hq) hd⟩

end
end IsingLattice.FreeEndpoint
