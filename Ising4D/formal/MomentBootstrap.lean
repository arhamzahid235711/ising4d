import Ising4D.formal.MomentEntry

/-!
# A first-crossing argument for the sixteenth moment

The one-sided comparison is needed only when m₁₆ is at least K h⁸.
The clipping estimate is needed only below or at this level. The entry
argument and the fact that the derivative points strictly inward at
equality together propagate the moment bound to the full critical tail.
-/

namespace IsingLattice.Endpoint
noncomputable section
open Filter Thermal
open scoped Topology

variable {β α γ K : ℝ}

theorem height_hasDerivAt (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) :
    HasDerivAt (height i)
      (driftScale β / chi β * height i β * (1 + normalizedDefect i β)) β := by
  have hp := height_pos i hβ hs
  have hq := q_pos hβ.le hs
  have hc := chi_pos hβ.le hs
  have he : height i β * (1 + normalizedDefect i β) =
      conditionedEndpoint β (coordinatePower i 2) - m2 i β := by
    change height i β * (1 + secondDefect i β / height i β) = _
    rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne',height,secondDefect,unrestricted_second hβ.le hs i]
    ring
  rw [mul_assoc (_ / chi β),he]
  apply (((axialMoment_hasDerivAt hβ hs i 2).div
    (chi_hasDerivAt_of_summable hβ hs) hc.ne').add_const (1/4)).congr_deriv
  rw [driftScale, conditionedEndpoint, m2]
  field_simp
  ring

theorem threshold_hasDerivAt (i : Fin 4) (K : ℝ) (hβ : 0 < β) (hs : Summable (G β)) :
    HasDerivAt (threshold i K)
      (driftScale β * (K * height i β ^ 8) * (9 + 8 * normalizedDefect i β)) β := by
  have hχ := chi_pos hβ.le hs
  have hc : HasDerivAt chi (driftScale β) β := chi_hasDerivAt_of_summable hβ hs
  apply ((hc.const_mul K).mul ((height_hasDerivAt i hβ hs).pow 8)).congr_deriv
  norm_num
  field_simp
  ring

theorem threshold_le_iff (i : Fin 4) (K : ℝ) (hβ : 0 < β) (hs : Summable (G β)) :
    threshold i K β ≤ axialMoment i 16 β ↔ K * height i β ^ 8 ≤ m16 i β := by
  rw [threshold,m16,le_div_iff₀ (chi_pos hβ.le hs),mul_right_comm K]

theorem mass_le_iff (i : Fin 4) (K : ℝ) (hβ : 0 < β) (hs : Summable (G β)) :
    axialMoment i 16 β ≤ threshold i K β ↔ m16 i β ≤ K * height i β ^ 8 := by
  rw [threshold,m16,div_le_iff₀ (chi_pos hβ.le hs),mul_right_comm K]

theorem threshold_slope (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) (hK : 0 < K)
    (he : axialMoment i 16 β = threshold i K β)
    (hu : end16 i β ≤ 4 * m16 i β) (hd : |normalizedDefect i β| ≤ 1/2) :
    driftScale β * end16 i β <
      driftScale β * (K * height i β ^ 8) * (9 + 8 * normalizedDefect i β) := by
  have hm := (mass_le_iff i K hβ hs).mp he.le
  have hp := mul_pos hK (pow_pos (height_pos i hβ hs) 8)
  rw [mul_assoc]
  apply mul_lt_mul_of_pos_left _ (driftScale_pos hβ hs)
  have hnum : 4 < 9 + 8 * normalizedDefect i β := by linarith only [(abs_le.mp hd).1]
  exact lt_of_le_of_lt (by linarith only [hu,hm] : end16 i β ≤ K * height i β ^ 8 * 4)
    (mul_lt_mul_of_pos_left hnum hp)

/-- Once below the threshold, the moment cannot leave it. The slope
comparison is needed only at exact equality. -/
theorem threshold_propagation (i : Fin 4) (hα : 0 < α) (hγ : γ < betaC) (hag : α ≤ γ)
    (hK : 0 < K) (h0 : axialMoment i 16 α ≤ threshold i K α)
    (hb : ∀ b ∈ Set.Ico α γ, axialMoment i 16 b = threshold i K b →
      end16 i b ≤ 4 * m16 i b ∧ |normalizedDefect i b| ≤ 1/2) :
    axialMoment i 16 γ ≤ threshold i K γ := by
  have hp (x) (hx : x ∈ Set.Icc α γ) := hα.trans_le hx.1
  have hs (x) (hx : x ∈ Set.Icc α γ) := summable_of_lt_betaC
    (hp x hx).le (hx.2.trans_lt hγ)
  have hd (x) (hx : x ∈ Set.Icc α γ) := mass16_hasDerivAt i (hp x hx) (hs x hx)
  have ht (x) (hx : x ∈ Set.Icc α γ) := threshold_hasDerivAt i K (hp x hx) (hs x hx)
  refine image_le_of_deriv_right_lt_deriv_boundary'
    (f' := fun b => driftScale b * end16 i b)
    (B' := fun b => driftScale b * (K * height i b ^ 8) * (9 + 8 * normalizedDefect i b))
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt) h0
    (fun x hx => (ht x hx).continuousAt.continuousWithinAt)
    (fun x hx => (ht x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt) ?_ ⟨hag,le_rfl⟩
  intro b hbe he
  have hbi := Set.Ico_subset_Icc_self hbe
  exact threshold_slope i (hp b hbi) (hs b hbi) hK he (hb b hbe he).1 (hb b hbe he).2


/-- This comparison is one-sided, and is only required where the high
moment is at least the threshold. -/
def UpperAtThreshold (i : Fin 4) (K : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, K * height i (betaC-t)^8 ≤ m16 i (betaC-t) →
    end16 i (betaC-t) ≤ 4 * m16 i (betaC-t)

theorem eventual_trap (i : Fin 4) (hK : 0 < K) (hu : UpperAtThreshold i K)
    (hd : ∀ᶠ t in 𝓝[>] 0, m16 i (betaC-t) ≤ K * height i (betaC-t)^8 →
      |normalizedDefect i (betaC-t)| ≤ 1/2) :
    ∀ᶠ t in 𝓝[>] 0, m16 i (betaC-t) ≤ K * height i (betaC-t)^8 := by
  obtain ⟨r,⟨hr,hrc,_⟩,h⟩ := ((eventual_logSize_lower ordered_nonempty).and
    (eventually_prefix (Filter.Eventually.and hu hd))).exists
  have ha := sub_pos.mpr hrc
  have hc := sub_lt_self betaC hr
  have hlate (b) (hb : b ∈ Set.Ioo (betaC-r) betaC) :
      (K * height i b ^ 8 ≤ m16 i b → end16 i b ≤ 4 * m16 i b) ∧
      (m16 i b ≤ K * height i b ^ 8 → |normalizedDefect i b| ≤ 1/2) := by
    have h' := h (betaC-b) ⟨sub_pos.mpr hb.2, by linarith only [hb.1]⟩
    simpa only [sub_sub_cancel] using h'
  have hb0 (b) (hb : b ∈ Set.Ioo (betaC-r) betaC) := ha.trans hb.1
  have hsum (b) (hb : b ∈ Set.Ioo (betaC-r) betaC) :=
    summable_of_lt_betaC (hb0 b hb).le hb.2
  obtain ⟨b,hb,hstart⟩ := exists_entry i ha hc hK (fun x hx hu' =>
    (hlate x hx).1 ((threshold_le_iff i K (hb0 x hx) (hsum x hx)).mp hu'.le))
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (sub_pos.mpr hb.2)).filter_mono nhdsWithin_le_nhds] with t ht hbt
  have hgc := sub_lt_self betaC ht
  have hbg : b ≤ betaC-t := by linarith only [hbt]
  have hg := (hb0 b hb).trans_le hbg
  apply (mass_le_iff i K hg (summable_of_lt_betaC hg.le hgc)).mp
  apply threshold_propagation i (hb0 b hb) hgc hbg hK hstart
  intro x hx he
  have hx' : x ∈ Set.Ioo (betaC-r) betaC := ⟨hb.1.trans_le hx.1, hx.2.trans hgc⟩
  exact ⟨(hlate x hx').1 ((threshold_le_iff i K (hb0 x hx') (hsum x hx')).mp he.ge),
    (hlate x hx').2 ((mass_le_iff i K (hb0 x hx') (hsum x hx')).mp he.le)⟩

theorem unrestricted_height (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    (hu : m16 i β ≤ K * height i β ^ 8) :
    unrestrictedEndpoint β (coordinatePower i 16) ≤
      (3^16 * (2*K + 4^8)) * height i β ^ 8 := by
  have h0 := m2_pos hβ hs i
  have h1 : 1 ≤ (4:ℝ)^8 * height i β ^ 8 := by
    rw [← mul_pow]
    exact one_le_pow₀ (by unfold height; linarith only [h0])
  refine (unrestricted_sixteen i hβ.le hs).trans ?_
  rw [mul_assoc ((3:ℝ)^16), add_mul, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu
    (by norm_num)) h1) (by positivity)

/-- The moment bound is obtained by entry and propagation. No
temperature-dependent choice of K or initial condition is allowed. -/
theorem trapped_moment (i : Fin 4) {A E : ℝ} (hK : 0 < K)
    (hB : ∀ᶠ t in 𝓝[>] 0, B t ≤ A * T t)
    (hu : UpperAtThreshold i K) (he : ClippedEstimate i E) :
    ∀ᶠ t in 𝓝[>] 0, m16 i (betaC-t) ≤ K * height i (betaC-t)^8 := by
  let M : ℝ := 3^16 * (2*K + 4^8)
  let L : ℝ := 16 * betaC * A
  have hM : 0 ≤ M := by unfold M; positivity
  have ht : Tendsto (fun t => (E+L*M) * T t ^ (-(3:ℝ)/2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_div, mul_zero] using
      (rpow_tendsto_zero (by norm_num : (0:ℝ) < 3/2)).const_mul (E+L*M)
  apply eventual_trap i hK hu
  filter_upwards [hB,rough_of_upper hB,he,eventual_logSize_lower ordered_nonempty,
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with t hb hr hc h0 hsmall h16
  obtain ⟨ht,htc,hT,_⟩ := h0
  have hβ := sub_pos.mpr htc
  have hs := summable_of_lt_betaC hβ.le (sub_lt_self _ ht)
  exact (clipped_to_defect i ht htc hT hM (inverse_q ht htc hr hb)
    (unrestricted_height i hβ hs h16) hc).trans hsmall.le

theorem moment_sixteen (i : Fin 4) {A E : ℝ} (hK : 0 < K)
    (hB : ∀ᶠ t in 𝓝[>] 0, B t ≤ A * T t)
    (hu : UpperAtThreshold i K) (he : ClippedEstimate i E) :
    ∀ᶠ t in 𝓝[>] 0, m16 i (betaC-t) ≤ K * 2^8 * m2 i (betaC-t)^8 := by
  have hχ := critical_limits.1.comp (gap_tendsto_left betaC)
  filter_upwards [trapped_moment i hK hB hu he, eventual_logSize_lower ordered_nonempty,
    hχ.eventually (eventually_ge_atTop 10368)] with t h16 ht hlarge
  obtain ⟨ht,hc,_⟩ := ht
  have hβ := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hβ.le (sub_lt_self _ ht)
  have hh := height_pos i hβ hs
  have h1 : 1 ≤ height i (betaC-t) := by
    have hh' := chi_le_height i hβ hs
    change (10368 : ℝ) ≤ chi (betaC-t) at hlarge
    nlinarith only [hh',hlarge,hh]
  have h2 : height i (betaC-t) ≤ 2*m2 i (betaC-t) := by
    unfold height at h1 ⊢
    linarith only [h1]
  rw [mul_assoc K, ← mul_pow]
  exact h16.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le h2 _) hK.le)

theorem spatialD_of_upper (i : Fin 4) {A E : ℝ}
    (hA : 0 ≤ A) (hK : 0 < K) (hE : 0 ≤ E)
    (hB : ∀ᶠ t in 𝓝[>] 0, B t ≤ A * T t)
    (hu : UpperAtThreshold i K) (he : ClippedEstimate i E) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) :=
  spatialD_of_clip i hA (by positivity : 0 ≤ K * 2^8) hE hB (moment_sixteen i hK hB hu he) he

end
end IsingLattice.Endpoint
