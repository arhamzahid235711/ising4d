import Ising4D.formal.EndpointMass
import Ising4D.formal.SiteDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Endpoint masses and the exact thermal derivative on ℤ⁴

Work strictly inside the region of finite susceptibility. A single
summable profile at a larger inverse temperature dominates every site
derivative in the intervening interval. No monotonicity of the
disconnection event in inverse temperature is used.
-/

namespace IsingLattice
noncomputable section
open Endpoint Finset CurrentSwitch IsingCurrent

variable {β γ : ℝ} {φ : Site → ℝ}

/-- Expected displacement test conditioned on disconnection. -/
def conditionedEndpoint (β : ℝ) (φ : Site → ℝ) : ℝ := endpointAvg β φ / q β

theorem conditionedEndpoint_one (hβ : 0 ≤ β) (hs : Summable (G β)) :
    conditionedEndpoint β (fun _ => 1) = 1 := div_self (q_pos hβ hs).ne'

theorem conditionedEndpoint_bound (hβ : 0 ≤ β) (hs : Summable (G β))
    {C : ℝ} (hφ : ∀ v, |φ v| ≤ C) :
    |conditionedEndpoint β φ| ≤ C := by
  have h := q_pos hβ hs
  rw [conditionedEndpoint, abs_div, abs_of_pos h]
  exact (div_le_iff₀ h).mpr (endpointAvg_bound hβ hs hφ)


/-- Arbitrary signed displacement tests satisfying the two displayed
summability conditions. Distinct product weights in the two conditions
come from the value and derivative of the tested series. -/
theorem weighted_G_hasDerivAt (hβ : 0 < β) (hbg : β < γ) (hs : Summable (G γ))
    (hg : Summable (fun v => φ v * G β v))
    (hw : ∀ e, Summable (tested (majorant (G γ)) φ e)) :
    HasDerivAt (fun t => ∑' v, φ v * G t v)
      (8 * (chi β)^2 * endpointAvg β φ) β := by
  have hγ := (hβ.trans hbg).le
  have hS := summable_G_mono hβ.le hbg.le hs
  have hJ := tested_summable (J_nonneg hβ.le) (J_majorant hβ.le hbg.le) hw
  rw [endpoint_den_mul hβ.le hS, ← reindex _ _ (J_recenter hβ.le) (J_exchange β) hJ]
  have hI : β ∈ Set.Ioo (0 : ℝ) γ := ⟨hβ,hbg⟩
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun v t => φ v * G t v)
    (g' := fun v t => φ v * siteResponse (J t) v)
    (tested_majorant_site_summable (G_nonneg hγ) hw)
    isOpen_Ioo isPreconnected_Ioo ?_ ?_ hI hg hI
  · intro v t ht
    exact (G_hasDerivAt ht.1 ht.2 hs v).const_mul _
  · intro v t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (site_nonneg (J_nonneg ht.1.le) _)]
    exact mul_le_mul_of_nonneg_left (site_le_majorant (J_nonneg ht.1.le)
      (J_majorant ht.1.le ht.2.le) (G_nonneg hγ) hs v) (abs_nonneg _)

/-- Bounded tests need only summability of G at a slightly larger β. -/
theorem bounded_G_hasDerivAt (hβ : 0 < β) (hbg : β < γ) (hs : Summable (G γ))
    {C : ℝ} (hφ : ∀ v, |φ v| ≤ C) :
    HasDerivAt (fun t => ∑' v, φ v * G t v)
      (8 * (chi β)^2 * endpointAvg β φ) β := by
  have hS := summable_G_mono hβ.le hbg.le hs
  refine weighted_G_hasDerivAt hβ hbg hs ?_
    (majorant_bounded (G_nonneg (hβ.trans hbg).le) hs hφ)
  apply Summable.of_norm_bounded _ (hS.mul_left C)
  intro v
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G_nonneg hβ.le v)]
  exact mul_le_mul_of_nonneg_right (hφ _) (G_nonneg hβ.le _)

/-- The unscaled thermal identity, with every undirected bond counted once. -/
theorem chi_hasDerivAt (hβ : 0 < β) (hbg : β < γ) (hs : Summable (G γ)) :
    HasDerivAt chi (8 * (chi β)^2 * q β) β := by
  simpa only [one_mul, chi, q] using
    bounded_G_hasDerivAt hβ hbg hs (φ := fun _ => 1) (fun _ => le_rfl)

theorem inverse_chi_hasDerivAt (hβ : 0 < β) (hbg : β < γ) (hs : Summable (G γ)) :
    HasDerivAt (fun t => (chi t)⁻¹) (-(8 * q β)) β := by
  have h := chi_pos hβ.le (summable_G_mono hβ.le hbg.le hs)
  have hd := (chi_hasDerivAt hβ hbg hs).inv h.ne'
  rw [show -(8 * (chi β)^2 * q β) = (chi β)^2 * (-(8 * q β)) by ring,
    mul_div_cancel_left₀ _ (pow_pos h _).ne'] at hd
  exact hd

/-- Positive sign in the temperature gap t, for any reference point ξ
such that ξ−t lies in the interior of the summable region. -/
theorem thermal_hasDerivAt {ξ t : ℝ} (hβ : 0 < ξ-t) (hbg : ξ-t < γ) (hs : Summable (G γ)) :
    HasDerivAt (fun s => (chi (ξ-s))⁻¹) (8 * q (ξ-t)) t := by
  have hd := (inverse_chi_hasDerivAt hβ hbg hs).comp t
    ((hasDerivAt_id' t).const_sub ξ)
  simpa only [Function.comp_def, neg_mul_neg, mul_one] using hd


theorem chi_deriv_pos (hβ : 0 < β) (hbg : β < γ) (hs : Summable (G γ)) :
    0 < deriv chi β := by
  have hS := summable_G_mono hβ.le hbg.le hs
  rw [(chi_hasDerivAt hβ hbg hs).deriv]
  exact mul_pos (endpoint_den_pos hβ.le hS) (q_pos hβ.le hS)

/-- Exact d/dχ formula, written as a ratio of derivatives. -/
theorem weighted_G_div_chi (hβ : 0 < β) (hbg : β < γ) (hs : Summable (G γ))
    (hg : Summable (fun v => φ v * G β v))
    (hw : ∀ e, Summable (tested (majorant (G γ)) φ e)) :
    deriv (fun t => ∑' v, φ v * G t v) β / deriv chi β = conditionedEndpoint β φ := by
  have hS := summable_G_mono hβ.le hbg.le hs
  rw [(weighted_G_hasDerivAt hβ hbg hs hg hw).deriv,
    (chi_hasDerivAt hβ hbg hs).deriv, mul_div_mul_left _ _ (endpoint_den_pos hβ.le hS).ne']
  rfl

/-- Both copies of G are differentiated. The test on the right is frozen
at β. The product envelope dominates the derivative at every 0 < t < γ. -/
theorem infiniteBubble_hasDerivAt (hβ : 0 < β) (hbg : β < γ) (hs : Summable (G γ)) :
    HasDerivAt infiniteBubble (2 * (8 * (chi β)^2 * endpointAvg β (G β))) β := by
  have hγ := (hβ.trans hbg).le
  have hS := summable_G_mono hβ.le hbg.le hs
  have hu := (majorant_site_summable (G_nonneg hγ) hs).mul_left 2
  have hJ := J_tested_summable hβ.le hS (φ := G β) (C := 1)
    (fun v => by rw [abs_of_nonneg (G_nonneg hβ.le v)]; exact G_le_one hβ.le _)
  rw [endpoint_den_mul hβ.le hS, ← reindex _ _ (J_recenter hβ.le) (J_exchange β) hJ,
    ← tsum_mul_left]
  have hI : β ∈ Set.Ioo (0 : ℝ) γ := ⟨hβ,hbg⟩
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun v t => (G t v)^2) (g' := fun v t => 2 * (G t v * siteResponse (J t) v))
    hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ hI (G_sq_summable hβ.le hS) hI
  · intro v t ht
    have hd := G_hasDerivAt ht.1 ht.2 hs v
    change HasDerivAt (fun s => G s v) (siteResponse (J t) v) t at hd
    dsimp only
    rw [show 2 * (G t v * siteResponse (J t) v) =
      siteResponse (J t) v * G t v + G t v * siteResponse (J t) v by ring]
    simpa only [pow_two] using hd.mul hd
  · intro v t ht
    have hn := site_nonneg (J_nonneg ht.1.le) v
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (G_nonneg ht.1.le _) hn))]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hn (G_le_one ht.1.le _)).trans
      (site_le_majorant (J_nonneg ht.1.le) (J_majorant ht.1.le ht.2.le)
        (G_nonneg hγ) hs v)) (by norm_num)

/-- Bubble derivative in logarithmic susceptibility time. The left side
is χ times dB/dχ. -/
theorem infiniteBubble_log_response (hβ : 0 < β) (hbg : β < γ) (hs : Summable (G γ)) :
    chi β * (deriv infiniteBubble β / deriv chi β) =
      2 * chi β * conditionedEndpoint β (G β) := by
  have hS := summable_G_mono hβ.le hbg.le hs
  rw [(infiniteBubble_hasDerivAt hβ hbg hs).deriv, (chi_hasDerivAt hβ hbg hs).deriv,
    mul_div_assoc, mul_div_mul_left _ _ (endpoint_den_pos hβ.le hS).ne', conditionedEndpoint]
  ring

end
end IsingLattice
