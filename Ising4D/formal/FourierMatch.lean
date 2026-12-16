import Ising4D.formal.FourierEntrance

/-!
# Uniform Fourier match on a growing ball

Only a first-order comparison of bounded cosine tests is required.
The quantitative spatial slope comes from the clipped square and the
one-sided powered comparisons, separately. All frequency cutoffs here
are squared Euclidean radii multiplied by the susceptibility.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Endpoint Thermal FreeEndpoint
open scoped Topology

def CosineEstimate (E : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, ∀ k : Frequency, scaled k (betaC-t)^16 ≤ 8*T t →
    |conditionedEndpoint (betaC-t) (wave k) - unrestrictedEndpoint (betaC-t) (wave k)| ≤ E / (T t)^((7:ℝ)/8)

def Match (D M : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, ∀ k : Frequency, scaled k (betaC-t) ≤ scale t →
    |ratio k (betaC-t) - profile D (scaled k (betaC-t))| ≤ M / scale t ^ 6

variable {α β γ D E A R U I K : ℝ}

theorem near_profile (hD : 0 ≤ D) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hs : Summable (G β))
    (hR : 1 ≤ R) (hU : R^16 ≤ 8*U) (k : Frequency)
    (hr : scaled k β ≤ 1/R^7)
    (ht : |ratio k β - (1-D*scaled k β/2)| ≤
      A * (scaled k β + U ^ (-(1:ℝ)/2)) * scaled k β) :
    |ratio k β - profile D (scaled k β)| ≤ (4*A + D^2) / R^14 := by
  have h0 := zero_lt_one.trans_le hR
  have hp : 0 < U := by linarith only [hU,pow_pos h0 16]
  have hu : U ^ (-(1:ℝ)/2) ≤ 3 / R^7 := by
    rw [neg_div,Real.rpow_neg hp.le,←Real.sqrt_eq_rpow,←one_div,
      div_le_div_iff₀ (Real.sqrt_pos.2 hp) (by positivity),one_mul]
    have hh : R^14 ≤ 9*U := (pow_le_pow_right₀ hR (by norm_num : (14:ℕ) ≤ 16)).trans
      (by linarith only [hU,hp])
    have hh' : R^7/3 ≤ Real.sqrt U := by
      rw [Real.le_sqrt (by positivity) hp.le]
      rw [div_pow,←pow_mul]
      norm_num
      linarith only [hh]
    rwa [div_le_iff₀ (by norm_num : (0:ℝ)<3),mul_comm] at hh'
  have hx := scaled_nonneg hβ hs k
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hr hu) hA) hr hx
    (by positivity)
  have hd := profile_error hD hx
  have h1 := hd.trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hD) (by norm_num)) 2)
  refine (abs_sub_le _ (1-D*scaled k β/2) _).trans ?_
  rw [abs_sub_comm _ (profile D _)]
  refine (add_le_add (ht.trans hh) h1).trans ?_
  refine le_trans (b := (4*A+D^2/4)/R^14) (le_of_eq ?_) (div_le_div_of_nonneg_right ?_ (by positivity))
  · field_simp
    ring
  · linarith only [sq_nonneg D]

theorem small_square (hR : 1 ≤ R) (hc : R^32 ≤ chi γ)
    (k : Frequency) (hs : scaled k γ ≤ R) : square k ≤ 1/R^16 := by
  have h0 := zero_lt_one.trans_le hR
  rw [le_div_iff₀ (by positivity)]
  have h : square k * R^17 ≤ R := (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ hR (by norm_num : (17:ℕ) ≤ 32)).trans hc) (square_nonneg k)).trans hs
  apply le_of_mul_le_mul_right _ h0
  exact (le_of_eq (by ring)).trans (h.trans_eq (by ring))

theorem defect_bound (hE : 0 ≤ E) (hβ : 0 ≤ β) (hs : Summable (G β))
    (hR : 1 ≤ R) (hU : R^16 ≤ 8*U) (k : Frequency)
    (hk : square k ≤ 1/R^16)
    (he : |conditionedEndpoint β (wave k) - unrestrictedEndpoint β (wave k)| ≤ E/U^((7:ℝ)/8)) :
    |defect k β| ≤ (8*E+1) / R^14 := by
  have h0 := zero_lt_one.trans_le hR
  have hp : 0 < U := by linarith only [hU,pow_pos h0 16]
  have hr : R^14 ≤ 8 * U^((7:ℝ)/8) := by
    have h := Real.rpow_le_rpow (by positivity) hU (by norm_num : (0:ℝ) ≤ 7/8)
    rw [←Real.rpow_natCast_mul h0.le,Real.mul_rpow (by norm_num) hp.le] at h
    have h8 : (8:ℝ)^((7:ℝ)/8) ≤ 8 := by
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
        (by norm_num : (7:ℝ)/8 ≤ 1)).trans_eq (Real.rpow_one _)
    norm_num at h
    rw [show (14:ℝ) = ((14:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right h8 (by positivity))
  have h1 : E/U^((7:ℝ)/8) ≤ 8*E/R^14 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left hr hE).trans_eq (by ring)
  have h2 : |unrestrictedEndpoint β (wave k) - ratio k β ^ 2| ≤ 1/R^16 := by
    rw [unrestricted_wave hβ hs,←sub_one_mul,abs_mul]
    have h3 : |ratio k β ^ 2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (ratio_bound hβ hs k)
    exact (mul_le_of_le_one_right (abs_nonneg _) h3).trans
      ((orientation_error k).trans ((half_le_self (square_nonneg k)).trans hk))
  have h3 : 1/R^16 ≤ 1/R^14 := div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ hR (by norm_num))
  rw [defect,add_div]
  exact (abs_sub_le _ (unrestrictedEndpoint β (wave k)) _).trans (add_le_add (he.trans h1) (h2.trans h3))

theorem uniform_match (hir : InfraredMajorant betaC I) (hD : 0 ≤ D) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (ht : TaylorEstimate D A) (he : CosineEstimate E) :
    Match D (4*A+D^2+2*(8*E+1)) := by
  filter_upwards [entrance hir (ht.and he),scale_chi,eventual_logSize_lower ordered_nonempty]
    with t ha hr hg k hk
  obtain ⟨α,hα,hag,hχ,hp⟩ := ha
  let R := scale t
  let γ := betaC-t
  have hR : 1 ≤ R := le_trans (by norm_num) hr.1
  have h0 := zero_lt_one.trans_le hR
  have hγ : γ < betaC := sub_lt_self _ hg.1
  have hg0 := hα.trans_le hag
  have hs := summable_of_lt_betaC hg0.le hγ
  have hc := chi_pos hg0.le hs
  have hαs := summable_G_mono hα.le hag hs
  have h1 : scaled k α ≤ 1/R^7 := by
    rw [scaled,hχ,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ R^7)).trans_eq
      (by change R*R^7 = 1*R^8; ring)
  have h2 := hp α ⟨le_rfl,hag⟩
  have hta := h2.1.1 k
  rw [sub_sub_cancel] at hta
  have h3 := near_profile hD hA hα.le hαs hR (hr.2.1.le.trans h2.2) k h1 hta
  have h4 := small_square hR hr.2.2 k hk
  have h5 (b) (hb : b ∈ Set.Icc α γ) : |defect k b| ≤ (8*E+1)/R^14 := by
    have hb0 := hα.trans_le hb.1
    have hbs := summable_G_mono hb0.le hb.2 hs
    have hh : scaled k b ≤ R := (mul_le_mul_of_nonneg_left
      (chi_mono hb0.le hb.2 hs) (square_nonneg k)).trans hk
    have hu := hr.2.1.le.trans (hp b hb).2
    have hw := (hp b hb).1.2 k
    rw [sub_sub_cancel] at hw
    exact defect_bound hE hb0.le hbs hR hu k h4
      (hw ((pow_le_pow_left₀ (scaled_nonneg hb0.le hbs k) hh 16).trans hu))
  refine (match_from_entry hα hγ hag hD (by positivity : 0 < (8*E+1)/R^14) k h3 h5).trans ?_
  have hratio : chi γ / chi α = R^8 := by
    rw [hχ]
    change chi γ / (chi γ / R^8) = R^8
    field_simp
  rw [hratio]
  apply le_of_eq
  change _ = (4*A+D^2+2*(8*E+1))/R^6
  field_simp
  ring

theorem match_of_cuts (i : Fin 4) (h : PowerCuts i I K) (hE : 0 ≤ E)
    (he : CosineEstimate E) :
    ∃ D M, 0 < D ∧ 0 ≤ M ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧ Match D M := by
  obtain ⟨D,A,hD,hA,hd,ht⟩ := taylor_of_cuts i h
  exact ⟨D,_,hD,by positivity,hd,uniform_match h.critical hD.le hA.le hE ht he⟩

end
end IsingLattice.Spectral
