import Ising4D.formal.PinCovarianceAt

/-!
# Uniform covariance for a pinned mark in a thermal window

The inner mark reads the component up to R425. Cut it off at R420.
Separate the two groups of counts beyond R410. Use the last crossing
of R400 to detect membership beyond R390. Eligibility of the pin starts
at R360. All radii refer to the same warmer deficit.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Charges Narrow PalmEstimate Grid IsingCurrent Ordered
open scoped Classical Topology

theorem constant_products {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      Comparison (betaC-s) 0 (fun _ => (chi (betaC-s))⁻¹)
        (radius b t) (radius b t) (radius a t) (logPrice (radius b t) (radius a t)) := by
  obtain ⟨_,_,u⟩ := lattice_ceiling
  obtain ⟨J,hJ⟩ := u.ordinary_gap (show 0 < 2/(b-a) from div_pos (by norm_num)
    (sub_pos.mpr hab)) (show (0:ℝ)<1/100 by norm_num)
  filter_upwards [CutoffRange.eventually,grid_cutoff,radius_bounds ha,
    radius_bounds (ha.trans hab),Temperature.radius_lt ha hab,Temperature.radius_gap_le ha hab,
    (radius_log_top ha).eventually_ge_atTop J,
    (eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t ht hcut hu hv hr hg hj hβ s hs
  have hM := uniform_cutoff (hcut.restrict ht.1.le hu.2.2.2.2.2) hs.2.1
  exact hJ 0 hs.1 (hs.2.1.trans hβ) hM ((by decide : 1 ≤ 2).trans hv.1) hr hj hg

theorem pin_covariance_scale {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      16*(betaC-s)*(pinError irCost (threshold s) K (logPrice (radius 420 t) (radius 410 t))
        (radius 425 t) (radius 420 t) + 2*gapError 2 irCost (radius 400 t) (radius 390 t)) ≤
          1/T t^n := by
  have hmesh := Rapid.mesh (by norm_num : (0:ℝ)<410) (by norm_num : (410:ℝ)<420)
  have hp := Rapid.pin_error_shifted (by norm_num : (0:ℝ)<420)
    (by norm_num : (420:ℝ)<425) hK hmesh (n+1)
  have hg := Rapid.gap (by norm_num : (0:ℝ)<390) (by norm_num : (390:ℝ)<400)
  filter_upwards [CutoffRange.eventually,hp,hg (n+1),T_atTop.eventually_ge_atTop (48*betaC)]
    with t ht h₁ h₂ h₃ s hs
  have hβ := sub_nonneg.mpr (hs.2.1.trans ht.2.1.le)
  have h := ht.pos
  have hm := (h₁ s (h.trans_le (T_antitone hs.1 hs.2.1))
    (by linarith only [hs.2.2,h])).2
  have he := (le_div_iff₀ (pow_pos h (n+1))).mpr h₂.2
  refine (mul_le_mul_of_nonneg_left
    (add_le_add hm (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hβ)).trans ?_
  rw [pow_succ]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (T t ^ n)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hs.1,h₃]) (by positivity)

theorem pin_covariance_power (n : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ᶠ S : Finset Site in atTop, ∀ z a : S, z.val = 0 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val →
      ∀ F : Set S → ℝ, (∀ P, 0 ≤ F P ∧ F P ≤ 1) →
      (∀ P Q, (∀ v : S, radius 390 t < maxRadius v.val → (v ∈ P ↔ v ∈ Q)) → F P = F Q) →
      let β := betaC-s
      integral (pinVisit β z a) (fun P => localMark β S z (radius 430 t) (radius 425 t) P * F P) ≤
        markPrice β S z (radius 430 t) (radius 425 t) * integral (pinVisit β z a) F + 1/T t^n := by
  obtain ⟨K,hK,hp⟩ := path_scales
  have ha : (0:ℝ)<410 := by norm_num
  have hab : (410:ℝ)<420 := by norm_num
  have hc : (0:ℝ)<360 := by norm_num
  filter_upwards [CutoffRange.eventually,pin_products ha hab,constant_products ha hab,
      gap_scale (by norm_num : (0:ℝ)<390) (by norm_num : (390:ℝ)<400),
      radius_bounds (by norm_num : (0:ℝ)<425),
      Temperature.radius_lt (by norm_num : (0:ℝ)<420) (by norm_num : (420:ℝ)<425),
      Temperature.radius_lt (by norm_num : (0:ℝ)<400) (by norm_num : (400:ℝ)<410),
      Temperature.radius_lt hc (by norm_num : (360:ℝ)<410),
      radius_order hc (by norm_num : (360:ℝ)<420) 4,
      pin_covariance_scale hK.le n]
    with t ht h₁ h₂ hgap hr h₃ h₄ h₅ h₆ h₇ s hs
  have hβ := sub_pos.mpr (hs.2.1.trans_lt ht.2.1)
  have hu := sub_le_self betaC hs.1.le
  have hsum := summable_of_lt_betaC hβ.le (sub_lt_self betaC hs.1)
  have hξ := threshold_pos (ht.pos.trans_le (T_antitone hs.1 hs.2.1))
  have hm := hp _ _ (Nat.zero_lt_of_lt hr.1) h₃.le
  filter_upwards [products_available hβ.le (h₁ s hs) (h₂ s hs) h₅.le (farRadius s)]
    with S h z a hz he F hF hfar
  obtain ⟨hp₁,hp₂⟩ := h z a hz he
  exact (mixed_covariance hβ hsum hu (Sliding.infrared_at hβ.le hu) hK.le hξ (Real.exp_pos _).le
    hgap hm h₃.le h₄ h₆ hz he hp₁ hp₂ F hF hfar).trans (add_le_add le_rfl (h₇ s hs))

theorem pin_covariance :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ᶠ S : Finset Site in atTop, ∀ z a : S, z.val = 0 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val →
      ∀ F : Set S → ℝ, (∀ P, 0 ≤ F P ∧ F P ≤ 1) →
      (∀ P Q, (∀ v : S, radius 390 t < maxRadius v.val → (v ∈ P ↔ v ∈ Q)) → F P = F Q) →
      let β := betaC-s
      integral (pinVisit β z a) (fun P => localMark β S z (radius 430 t) (radius 425 t) P * F P) ≤
        markPrice β S z (radius 430 t) (radius 425 t) * integral (pinVisit β z a) F + 1/T t^150 :=
  pin_covariance_power 150

end
end IsingLattice.Thermal.Physical
