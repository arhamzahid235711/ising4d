import Ising4D.formal.ComponentTV

/-!
# Conditioning and convergence of finite free currents

Fixed source masks can be normalised once there is an admissible
configuration with positive factorial weight. The convergence estimate
exposes the loss from conditioning. The denominator is the *limiting*
source product and must be strictly positive for this argument.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

variable {β : ℝ} {A B : Bits Site} {P : Finset Site} {S : Finset Site}

def Admissible (β : ℝ) (A : Bits Site) : Prop :=
  ∃ (S : Finset Site) (n : Counts (bonds S)), (graph S).boundary n = A ∧
    0 < weight (fun _ => β) n

theorem eventually_finiteCorr_pos (hβ : 0 ≤ β) (ha : 0 < freeCorr β A) :
    ∀ᶠ S in atTop, 0 < finiteCorr S β A := (finiteCorr_tendsto hβ A).eventually_const_lt ha

theorem freeCorr_pos_iff (hβ : 0 ≤ β) :
    0 < freeCorr β A ↔ Admissible β A := by
  constructor
  · intro ha
    obtain ⟨S,hS⟩ := (eventually_finiteCorr_pos hβ ha).exists
    by_contra h
    have hz (n : Counts (bonds S)) : mass (graph S) (fun _ => β) A n = 0 := by
      by_cases hn : (graph S).boundary n = A
      · rw [mass,if_pos hn]
        exact le_antisymm (le_of_not_gt fun hp => h ⟨S,n,hn,hp⟩)
          (weight_nonneg _ (fun _ => hβ) _)
      · simp [mass,hn]
    simp only [finiteCorr,correlation,Z,hz,tsum_zero,zero_div,lt_self_iff_false] at hS
  · rintro ⟨S,n,hn,hp⟩
    have h := mass_le_Z (graph S) (fun _ => β) A (fun _ => hβ) n
    rw [mass,if_pos hn] at h
    exact (div_pos (hp.trans_le h) (Z_pos (graph S) _ (fun _ => hβ))).trans_le
      (finiteCorr_le S hβ A)

/-- The actual finite pair with each source partition in its denominator. -/
def paddedProbability (β : ℝ) (A B : Bits Site) (S : Finset Site) :
    Measure (Counts Edge × Counts Edge) :=
  Measure.sum fun p : Counts (bonds S) × Counts (bonds S) =>
    ENNReal.ofReal (prob (graph S) (fun _ => β) A p.1 * prob (graph S) (fun _ => β) B p.2) •
      Measure.dirac (padPair S p.1 p.2)

theorem padded_scale (hβ : 0 ≤ β) (A B : Bits Site) (S : Finset Site) :
    padded β A B S = ENNReal.ofReal (finiteCorr S β A * finiteCorr S β B) •
      paddedProbability β A B S := by
  ext U _
  rw [padded,paddedProbability,Measure.sum_apply_of_countable,Measure.smul_apply,
    Measure.sum_apply_of_countable,smul_eq_mul,← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg (finiteCorr_nonneg S hβ A) (finiteCorr_nonneg S hβ B)),
    W_eq_correlation_mul_prob _ _ _ (fun _ => hβ), W_eq_correlation_mul_prob _ _ _ (fun _ => hβ),
    finiteCorr,finiteCorr]
  rw [mul_mul_mul_comm (correlation _ _ A)]

theorem paddedProbability_isProbability (hβ : 0 ≤ β)
    (ha : 0 < finiteCorr S β A) (hb : 0 < finiteCorr S β B) :
    IsProbabilityMeasure (paddedProbability β A B S) := by
  constructor
  have h := padded_total hβ A B S
  rw [padded_scale hβ,Measure.smul_apply,smul_eq_mul] at h
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (mul_pos ha hb)).ne'
    ENNReal.ofReal_ne_top).mp
  rwa [mul_one]

theorem pair_scale (hβ : 0 ≤ β) (ha : 0 < freeCorr β A) (hb : 0 < freeCorr β B) :
    (measure β A).prod (measure β B) = ENNReal.ofReal (freeCorr β A * freeCorr β B) •
      ((probability β A).prod (probability β B)) := by
  letI := probability_isProbability hβ A ha
  letI := probability_isProbability hβ B hb
  apply Measure.prod_eq
  intro U V _ _
  rw [Measure.smul_apply,Measure.prod_prod,smul_eq_mul,ENNReal.ofReal_mul ha.le,
    mul_mul_mul_comm, probability, probability,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_assoc (ENNReal.ofReal (freeCorr β A)),
    ← mul_assoc (ENNReal.ofReal (freeCorr β B)),
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top,
    one_mul,one_mul]

/-- A quantitative conditioning inequality. Neither the event nor the
finite system has been divided by a vanishing source probability. -/
theorem conditioning_error (hβ : 0 ≤ β) (ha : 0 < freeCorr β A) (hb : 0 < freeCorr β B)
    (ha' : 0 < finiteCorr S β A) (hb' : 0 < finiteCorr S β B)
    (U : Set (Counts Edge × Counts Edge)) :
    freeCorr β A * freeCorr β B * |(paddedProbability β A B S).real U -
        ((probability β A).prod (probability β B)).real U| ≤
      |finiteCorr S β A * finiteCorr S β B - freeCorr β A * freeCorr β B| +
        |(padded β A B S).real U - ((measure β A).prod (measure β B)).real U| := by
  letI := paddedProbability_isProbability hβ ha' hb'
  have h : (paddedProbability β A B S).real U ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  rw [padded_scale hβ,pair_scale hβ ha hb,measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (mul_pos ha' hb').le,
    ENNReal.toReal_ofReal (mul_pos ha hb).le]
  conv_lhs => rw [← abs_of_pos (mul_pos ha hb),← abs_mul,mul_sub]
  refine (abs_sub_le _ ((finiteCorr S β A * finiteCorr S β B) *
    (paddedProbability β A B S).real U) _).trans (add_le_add ?_ le_rfl)
  rw [← sub_mul,abs_mul,abs_of_nonneg measureReal_nonneg,abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) h

/-- Uniform convergence of the true source probabilities on all
joint explored-component events at a fixed summable temperature. -/
theorem probability_component_tv (hβ : 0 ≤ β) (hs : Summable (G β)) (hA : Supported A P)
    (ha : 0 < freeCorr β A) (hb : 0 < freeCorr β B) (R : Finset Site)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S in atTop, ∀ U, ReadsComponents R U →
      |(paddedProbability β A B S).real U -
        ((probability β A).prod (probability β B)).real U| < ε := by
  have he : 0 < freeCorr β A * freeCorr β B * ε / 2 := half_pos (mul_pos (mul_pos ha hb) hε)
  have ht := Metric.tendsto_nhds.mp ((finiteCorr_tendsto hβ A).mul (finiteCorr_tendsto hβ B))
    _ he
  filter_upwards [component_tv hβ hs hA B R he,ht,eventually_finiteCorr_pos hβ ha,
    eventually_finiteCorr_pos hβ hb] with S hS ht' ha' hb'
  intro U hu
  rw [Real.dist_eq] at ht'
  apply lt_of_mul_lt_mul_left _ (mul_pos ha hb).le
  exact (conditioning_error hβ ha hb ha' hb' U).trans_lt
    ((add_lt_add ht' (hS U hu)).trans_eq (add_halves _))

end
end IsingLattice.Cylinder
