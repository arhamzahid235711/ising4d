import Ising4D.formal.LengthTransfer

/-!
# A corrected second moment and a sufficient endpoint estimate for D

Adding 1/(4χ) to D cancels the contribution of the bond displacement.
The exact drift then involves only the centered endpoint defect. A bound
of order (log χ)^(−3/2) on this defect is sufficient for a strictly
positive limit and the claimed half-power rate. No lower bound on
m₂/χ is assumed in this implication.
-/

namespace IsingLattice
noncomputable section
open Filter Thermal
open scoped Topology

def correctedD (i : Fin 4) (β : ℝ) : ℝ := spatialD i β + (chi β)⁻¹ / 4

def secondDefect (i : Fin 4) (β : ℝ) : ℝ :=
  conditionedEndpoint β (coordinatePower i 2) - unrestrictedEndpoint β (coordinatePower i 2)

def normalizedDefect (i : Fin 4) (β : ℝ) : ℝ := secondDefect i β / (m2 i β + 1/4)

theorem correctedD_pos {β : ℝ} (hβ : 0 < β) (hs : Summable (G β)) (i : Fin 4) :
    0 < correctedD i β := by
  have hχ := chi_pos hβ.le hs
  exact add_pos (spatialD_pos hβ hs i) (by positivity)

theorem correctedD_mul_chi {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) (i : Fin 4) :
    correctedD i β * chi β = m2 i β + 1/4 := by
  have hχ := chi_pos hβ hs
  rw [correctedD, spatialD, m2]
  field_simp
  ring

theorem correctedD_hasDerivAt {β : ℝ} (hβ : 0 < β) (hs : Summable (G β)) (i : Fin 4) :
    HasDerivAt (correctedD i) (8 * q β * secondDefect i β) β := by
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hβ.le hs
  apply ((spatialD_hasDerivAt hβ hs i).add
    ((inverse_chi_hasDerivAt hβ hbg hg).div_const 4)).congr_deriv
  rw [secondDefect, unrestricted_second hβ.le hs]
  ring

namespace Thermal
variable {a t C : ℝ}

def logSize (t : ℝ) : ℝ := Real.log (chi (betaC-t))
def speed (t : ℝ) : ℝ := 8 * q (betaC-t) * chi (betaC-t)
def logD (i : Fin 4) (t : ℝ) : ℝ := Real.log (correctedD i (betaC-t))

theorem logSize_hasDerivAt (ht : 0 < t) (htc : t < betaC) :
    HasDerivAt logSize (-(speed t)) t := by
  have hβ := sub_pos.mpr htc
  have hs := summable_of_lt_betaC hβ.le (sub_lt_self _ ht)
  have hχ := chi_pos hβ.le hs
  have h := ((chi_hasDerivAt_of_summable hβ hs).log hχ.ne').comp t
    ((hasDerivAt_id' t).const_sub betaC)
  apply h.congr_deriv
  unfold speed
  field_simp
  ring

theorem speed_pos (ht : 0 < t) (htc : t < betaC) : 0 < speed t := by
  have hβ := sub_nonneg.mpr htc.le
  have hs := summable_of_lt_betaC hβ (sub_lt_self _ ht)
  exact mul_pos (mul_pos (by norm_num) (q_pos hβ hs)) (chi_pos hβ hs)

theorem logD_hasDerivAt (i : Fin 4) (ht : 0 < t) (htc : t < betaC) :
    HasDerivAt (logD i) (-(speed t) * normalizedDefect i (betaC-t)) t := by
  have hβ := sub_pos.mpr htc
  have hs := summable_of_lt_betaC hβ.le (sub_lt_self _ ht)
  have hχ := chi_pos hβ.le hs
  have hD := correctedD_pos hβ hs i
  have h := ((correctedD_hasDerivAt hβ hs i).log hD.ne').comp t
    ((hasDerivAt_id' t).const_sub betaC)
  apply h.congr_deriv
  rw [speed, normalizedDefect, ← correctedD_mul_chi hβ.le hs]
  field_simp
  ring

theorem logSize_lower (ht : 0 < t) (htc : t < betaC) :
    T t - Real.log 8 ≤ logSize t := by
  have h := Real.log_le_log (by positivity : 0 < 1 / (8*t)) (chi_lower ht htc)
  rw [show 1 / (8*t) = (1/t)/8 by ring, Real.log_div (by positivity) (by norm_num)] at h
  exact h

theorem eventual_logSize_lower (hne : ordered.Nonempty) :
    ∀ᶠ t in 𝓝[>] 0, 0 < t ∧ t < betaC ∧ 1 ≤ T t ∧ (1/2)*T t ≤ logSize t := by
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (betaC_pos hne)).filter_mono nhdsWithin_le_nhds,
    T_atTop.eventually (eventually_ge_atTop 1),
    T_atTop.eventually (eventually_ge_atTop (2 * Real.log 8))] with t ht htc h1 h2
  exact ⟨ht,htc,h1,by linarith only [h2,logSize_lower ht htc]⟩

/-- A positive primitive for an integrable upper estimate on the
absolute logarithmic slope. -/
def barrier (C t : ℝ) := 2 * C * logSize t ^ (-(1 : ℝ)/2)

theorem barrier_hasDerivAt (C : ℝ) (ht : 0 < t) (htc : t < betaC)
    (hL : 0 < logSize t) :
    HasDerivAt (barrier C) (C * speed t * logSize t ^ (-(3 : ℝ)/2)) t := by
  have hl := logSize_hasDerivAt ht htc
  have hd := (((hl.log hL.ne').mul_const (-(1 : ℝ)/2)).exp).const_mul (2*C)
  have he : barrier C =ᶠ[𝓝 t] (fun u =>
      2 * C * Real.exp (Real.log (logSize u) * (-(1 : ℝ)/2))) := by
    filter_upwards [hl.continuousAt.tendsto.eventually_const_lt hL] with u hu
    rw [barrier, Real.rpow_def_of_pos hu]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  rw [show -(3 : ℝ)/2 = -1/2 + -1 by norm_num, Real.rpow_add hL,
    Real.rpow_neg_one, Real.rpow_def_of_pos hL]
  field_simp
  ring


/-- If both one-sided envelopes move inward toward zero, there is a
single scalar between them on the entire interval. The proof uses no
pre-existing limit or bound on g. -/
theorem barrier_center {g h u v : ℝ → ℝ}
    (hband : ∀ᶠ t in 𝓝[>] 0, 0 ≤ h t ∧ HasDerivAt g (u t) t ∧
      HasDerivAt h (v t) t ∧ |u t| ≤ v t) :
    ∃ L, ∀ᶠ t in 𝓝[>] 0, |g t - L| ≤ h t := by
  obtain ⟨δ,hδ,hd⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hband
  let I := Set.Ioo 0 δ
  have hI : I.Nonempty := Set.nonempty_Ioo.mpr hδ
  let lo := fun t => g t - h t
  let hi := fun t => g t + h t
  have hd' (t) (ht : t ∈ I) :
      0 ≤ h t ∧ HasDerivAt g (u t) t ∧ HasDerivAt h (v t) t ∧ |u t| ≤ v t := hd ht
  have hl (t) (ht : t ∈ I) : HasDerivAt lo (u t - v t) t :=
    (hd' t ht).2.1.sub (hd' t ht).2.2.1
  have hh (t) (ht : t ∈ I) : HasDerivAt hi (u t + v t) t :=
    (hd' t ht).2.1.add (hd' t ht).2.2.1
  have hlm : AntitoneOn lo I := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun t ht => (hl t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hl t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hl t (interior_subset ht)).deriv]
      exact sub_nonpos.mpr (abs_le.mp (hd' t (interior_subset ht)).2.2.2).2
  have hhm : MonotoneOn hi I := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun t ht => (hh t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hh t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hh t (interior_subset ht)).deriv]
      linarith only [(abs_le.mp (hd' t (interior_subset ht)).2.2.2).1]
  have hle (t) (ht : t ∈ I) : lo t ≤ hi t :=
    (sub_le_self _ (hd' t ht).1).trans (le_add_of_nonneg_right (hd' t ht).1)
  have hupper (t) (ht : t ∈ I) : ∀ b ∈ lo '' I, b ≤ hi t := by
    rintro _ ⟨s,hs,rfl⟩
    rcases le_total s t with hst|hts
    · exact (hle s hs).trans (hhm hs ht hst)
    · exact (hlm ht hs hts).trans (hle t ht)
  refine ⟨sSup (lo '' I), (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨δ,hδ,?_⟩⟩
  intro t ht
  have h1 := le_csSup (show BddAbove (lo '' I) from ⟨hi t,hupper t ht⟩)
    (Set.mem_image_of_mem lo ht)
  have h2 := csSup_le (hI.image lo) (hupper t ht)
  change |g t - sSup (lo '' I)| ≤ h t
  dsimp only [lo,hi] at h1 h2 ⊢
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

theorem logD_rate (hne : ordered.Nonempty) (i : Fin 4) (hC : 0 ≤ C)
    (hdef : ∀ᶠ t in 𝓝[>] 0, |normalizedDefect i (betaC-t)| ≤
      C * logSize t ^ (-(3 : ℝ)/2)) :
    ∃ L, Rate (logD i) L (1/2) := by
  have hh : ∀ᶠ t in 𝓝[>] 0, 0 ≤ barrier C t ∧
      HasDerivAt (logD i) (-(speed t) * normalizedDefect i (betaC-t)) t ∧
      HasDerivAt (barrier C) (C * speed t * logSize t ^ (-(3 : ℝ)/2)) t ∧
      |-(speed t) * normalizedDefect i (betaC-t)| ≤
        C * speed t * logSize t ^ (-(3 : ℝ)/2) := by
    filter_upwards [eventual_logSize_lower hne, hdef] with t ht he
    obtain ⟨ht,hc,hT,hL⟩ := ht
    have hL0 := lt_of_lt_of_le (by linarith only [hT] : 0 < (1/2)*T t) hL
    refine ⟨mul_nonneg (by positivity) (Real.rpow_nonneg hL0.le _),
      logD_hasDerivAt i ht hc, barrier_hasDerivAt C ht hc hL0, ?_⟩
    rw [abs_mul, abs_neg, abs_of_pos (speed_pos ht hc), mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left he (speed_pos ht hc).le
  obtain ⟨L,hL⟩ := barrier_center (u := fun t => -(speed t) * normalizedDefect i (betaC-t))
    (v := fun t => C * speed t * logSize t ^ (-(3 : ℝ)/2)) hh
  refine ⟨L, 2 * C * ((1:ℝ)/2) ^ (-(1:ℝ)/2), by positivity, ?_⟩
  filter_upwards [hL,eventual_logSize_lower hne] with t he ht
  obtain ⟨_,_,hT,hl⟩ := ht
  have ht0 := zero_lt_one.trans_le hT
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hl
    (show -(1:ℝ)/2 ≤ 0 by norm_num)
  rw [Real.mul_rpow (by norm_num) ht0.le] at hpow
  rw [mul_assoc (2*C), ← neg_div]
  exact he.trans (mul_le_mul_of_nonneg_left hpow (by positivity))


theorem Rate.exp {f : ℝ → ℝ} {a ε : ℝ} (h : Rate f a ε) (hε : 0 < ε) :
    Rate (fun t => Real.exp (f t)) (Real.exp a) ε := by
  have hs : ∀ᶠ t in 𝓝[>] 0, |f t-a| < 1 :=
    ((h.tendsto hε).sub_const a).abs.eventually_lt_const (by simp)
  obtain ⟨K,hK,h⟩ := h
  refine ⟨Real.exp a * (2*K), by positivity, ?_⟩
  filter_upwards [h,hs] with t ht hs'
  have he : Real.exp (f t) - Real.exp a =
      Real.exp a * (Real.exp (f t-a) - 1) := by
    rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc,mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((Real.abs_exp_sub_one_le hs'.le).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num))) (Real.exp_pos _).le

theorem gap_le_inverse_root (ht : 0 < t) (hT : 1 ≤ T t) :
    t ≤ T t ^ (-((1:ℝ)/2)) := by
  have hT0 := zero_lt_one.trans_le hT
  have h : T t ≤ 1/t := by
    exact (Real.log_le_sub_one_of_pos (by positivity : 0 < 1/t)).trans
      (sub_le_self _ zero_le_one)
  have h' : t ≤ (T t)⁻¹ := by
    rw [← one_div]
    exact (le_one_div ht hT0).mpr h
  refine h'.trans ?_
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

/-- The corrected spatial amplitude has a finite log limit. The
correction is at most 2t by the elementary susceptibility bound. -/
theorem D_rate_of_defect (hne : ordered.Nonempty) (i : Fin 4) (hC : 0 ≤ C)
    (hdef : ∀ᶠ t in 𝓝[>] 0, |normalizedDefect i (betaC-t)| ≤
      C * logSize t ^ (-(3 : ℝ)/2)) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) := by
  obtain ⟨L,hL⟩ := logD_rate hne i hC hdef
  obtain ⟨K,hK,h⟩ := hL.exp (by norm_num)
  refine ⟨Real.exp L, Real.exp_pos _, K+2, by positivity, ?_⟩
  filter_upwards [h,eventual_logSize_lower hne] with t ht hh
  obtain ⟨ht0,hc,hT,_⟩ := hh
  have hβ := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hβ.le (sub_lt_self _ ht0)
  have hχ := chi_pos hβ.le hs
  rw [logD, Real.exp_log (correctedD_pos hβ hs i)] at ht
  have hc' : (chi (betaC-t))⁻¹ / 4 ≤ 2 * T t ^ (-((1:ℝ)/2)) := by
    have h0 : 0 < 8 * t := by positivity
    have hu := (one_div_le h0 hχ).mp (chi_lower ht0 hc)
    rw [one_div] at hu
    linarith only [hu, gap_le_inverse_root ht0 hT]
  rw [add_mul, add_comm (K * _)]
  refine (abs_sub_le _ (correctedD i (betaC-t)) _).trans (add_le_add ?_ ht)
  rw [correctedD, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]
  exact hc'

end Thermal
end
end IsingLattice
