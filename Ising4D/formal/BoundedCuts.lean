import Ising4D.formal.FirstPower
import Ising4D.formal.EarlyDominance
import Ising4D.formal.DetourUniform
import Ising4D.formal.SlidingInfrared

/-!
# A sufficient list of bounded comparisons for the spatial proof

The first product estimate needs accuracy T⁻³⁶ for the two nearest
roots at one cutoff. The later products, the common shift and the
path estimates retain the original errors. The sharp-length input
is the published DP inequality at the stated scales.
-/

namespace IsingLattice.FreeEndpoint
noncomputable section
open Filter Finset Endpoint Thermal Spectral
open scoped Topology

variable {β t I K b δ ε : ℝ} {n₀ : ℕ} {i : Fin 4}

def actualIR := PalmEstimate.pointCost Sliding.constant

theorem actualIR_nonneg : 0 ≤ actualIR :=
  zero_le_one.trans (Sliding.infrared.one_le critical_point_bounds.1.le)

/-- When the whole first comparison is already accurate, no new
product test is needed. The two selected roots use the same exterior
reference at the origin. -/
theorem accurate_first_of_windows (W : Windows) (hn : 1 ≤ W.n)
    (hsmall : (W.N₁:ℝ)^2 * T t^40 ≤ chi (betaC-t)) (hδ : δ ≤ 1/T t^36)
    (hp : ∀ x, maxRadius x ≤ W.n → ProductsAt (betaC-t) δ W x) :
    AccurateFirst t W.n := by
  refine ⟨W.N₁,hn.trans W.n₁,hsmall,?_⟩
  intro e he
  filter_upwards [hp 0 (by simp),hp e ((maxRadius_le_l1 e).trans (he.le.trans hn))]
    with S h0 he' a b ha hb
  refine ⟨a,?_,?_⟩
  · exact fun U F hU hF bu bf => ((h0 a a ha ha).first U F hU hF bu bf).trans hδ
  · exact fun U F hU hF bu bf => ((he' b a hb ha).first U F hU hF bu bf).trans hδ

/-- L is a uniform path constant chosen before the temperature.
The parameter 2 in Costs is the prefactor for the sharp exponential
bound. Every tested endpoint function is bounded by one. -/
def BoundedCuts (i : Fin 4) (K : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ᶠ t in 𝓝[>] 0, ∃ (ε : ℝ) (W : Windows) (δ d : ℝ) (u v : Site),
    let β := betaC-t
    Costs β 2 actualIR ε δ d W ∧ pathCost L W ≤ d ∧
    ε ≤ K * T t ^ (-(99:ℝ)/100) ∧ 1 ≤ W.n ∧
    maxRadius u ≤ W.n ∧ maxRadius v ≤ W.n ∧ u i = v i ∧
    (∀ x, maxRadius x ≤ W.n → ProductsAt β δ W x) ∧
    (∀ e, l1 e = 1 → qR β e W.s ≤ (1+ε/2) * q β) ∧
    AccurateFirst t W.n ∧
    MarkedAt β u v (clipSquare i (level i t)) (ε/4) (ε^2/2)

theorem epsilon_small (K : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, K * T t ^ (-(99:ℝ)/100) < 1/10 := by
  have h : Tendsto (fun t => K * T t ^ (-(99:ℝ)/100)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,neg_div] using
      (rpow_tendsto_zero (by norm_num : (0:ℝ) < 99/100)).const_mul K
  exact h.eventually_lt_const (by norm_num : (0:ℝ)<1/10)

theorem BoundedCuts.high (h : BoundedCuts i K) : HighComparison i := by
  apply high_of_first i Sliding.infrared
  filter_upwards [h 1 zero_lt_one,epsilon_small K,eventual_logSize_lower ordered_nonempty]
    with t hu hk ht
  obtain ⟨ε,W,δ,d,u,v,_,_,hε,_,_,_,_,_,hq,ha,_⟩ := hu
  have hβ := (sub_pos.mpr ht.2.1).le
  have hs := summable_of_lt_betaC hβ (sub_lt_self _ ht.1)
  refine ⟨W.n,ha,fun e he => (qR_antitone hβ hs e W.sn).trans ((hq e he).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [hε,hk]) (q_nonneg hβ)

theorem BoundedCuts.early (h : BoundedCuts i K) : EarlyEstimate |K| := by
  filter_upwards [h 1 zero_lt_one,epsilon_small K,eventual_logSize_lower ordered_nonempty]
    with t hu hk ht
  obtain ⟨ε,W,δ,d,u,v,hc,_,hε,hn,_,_,_,hp,hq,_⟩ := hu
  have hβ := (sub_pos.mpr ht.2.1).le
  have hs := summable_of_lt_betaC hβ (sub_lt_self _ ht.1)
  have hT := zero_lt_one.trans_le ht.2.2.1
  have hir := Sliding.infrared_at hβ (sub_le_self _ ht.1.le)
  exact ⟨ε,hc.pos,by linarith only [hε,hk],hε.trans (mul_le_mul_of_nonneg_right
    (le_abs_self K) (by positivity)),
    comparison_of_first hβ hs hir W hn hc.compare hc.near hq hp⟩

theorem BoundedCuts.clipped (h : BoundedCuts i K)
    (h₀ : 1 ≤ n₀) (hb : 0 < b) (hd : DP13 n₀ b) :
    ClippedEstimate i (27*K^2) := by
  obtain ⟨C,hc⟩ := hd.envelope_of_ir h₀ hb Sliding.infrared
  obtain ⟨L,hL,hcut⟩ := uniform_cutData hc actualIR_nonneg Sliding.infrared
  apply clipped_rate i K
  filter_upwards [h L hL,epsilon_small K,eventual_logSize_lower ordered_nonempty]
    with t hu hk ht
  obtain ⟨ε,W,δ,d,u,v,hc,hd,hε,hn,hu,hv,huv,hp,hq,_,hm⟩ := hu
  have hβ := (sub_pos.mpr ht.2.1).le
  have hs := summable_of_lt_betaC hβ (sub_lt_self _ ht.1)
  have hir := Sliding.infrared_at hβ (sub_le_self _ ht.1.le)
  exact ⟨ε,hc.pos.le,hε,hcut _ hβ (sub_le_self _ ht.1.le) hs W 2 actualIR ε δ d _
    i u v (by norm_num) actualIR_nonneg hir hc hd (by linarith only [hε,hk]) hn hu hv huv hp hq hm⟩

theorem BoundedCuts.moment (h : BoundedCuts i K)
    (h₀ : 1 ≤ n₀) (hb : 0 < b) (hd : DP13 n₀ b) :
    ∃ C, 0 ≤ C ∧ OneSided16 i C := by
  have hdp := hd.axial h₀ near_upper
  have hp := div_pos hb (mul_pos (by norm_num : (0:ℝ)<1283) critical_point_bounds.1)
  obtain ⟨A,hA,h32⟩ := rough32 i near_axial hp hdp Sliding.infrared
  have hu := coarse_budget Sliding.infrared
  exact ⟨1+A*(48*bubbleBudget actualIR),by unfold actualIR; positivity,
    high_moment i Sliding.infrared hA h32 h.high⟩

theorem BoundedCuts.taylor (h : BoundedCuts i K)
    (h₀ : 1 ≤ n₀) (hb : 0 < b) (hd : DP13 n₀ b) :
    ∃ D A, 0 < D ∧ 0 < A ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
      TaylorEstimate D A := by
  obtain ⟨C,hC,hM⟩ := h.moment h₀ hb hd
  have he := h.clipped h₀ hb hd
  have hB := (coarse_upper Sliding.infrared).mono fun _ ht => ht.2.1
  have hu := coarse_budget Sliding.infrared
  obtain ⟨D,hD,hdr⟩ := spatialD_of_moment_tests i (by positivity) hC (by positivity) hB hM he
  have hp := trapConstant_pos hC
  have h16 := moment_sixteen i hp hB (upper_at_threshold_of_moment i hM) he
  obtain ⟨A,hA,ht⟩ := taylor_estimate i (H := trapConstant C * 2^8)
    (by positivity) hD hdr h16
  exact ⟨D,A,hD,hA,hdr,ht⟩

end
end IsingLattice.FreeEndpoint
