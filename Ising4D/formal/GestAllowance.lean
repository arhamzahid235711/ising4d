import Ising4D.formal.GestResponse
import Ising4D.formal.WindowMatching

/-!
# The size of the integrated error on a physical window

Only the elementary susceptibility lower bound, a crude quadratic
upper bound for the bubble clock and the earlier price upper bound
are used. Neither the slope of the bubble nor the exponent enters.
-/

namespace IsingLattice.Gest
noncomputable section
open Filter Thermal Narrow Real
open Thermal.Physical
open scoped Classical Topology

variable {s t C M : ℝ}

theorem diagonal_small :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s → (chi (betaC-s))⁻¹^2 ≤ 64*toll t := by
  filter_upwards [PalmEstimate.CutoffRange.eventually,Temperature.deficit_rate 3,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with t ht h h1 s hs
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast] at h
  have hp := hs.1
  have hu := chi_lower hp (hs.2.1.trans_lt ht.2.1)
  have hn : 0 < 1 / (8*s) := by positivity
  have hχ : (chi (betaC-s))⁻¹ ≤ 8*s := by
    simpa only [one_div,inv_inv] using (one_div_le_one_div_of_le hn hu)
  have hl : s^2 ≤ toll t := by
    exact (sq_le (by linarith only [hp] : (0:ℝ) ≤ s) (hs.2.1.trans h1.le)).trans
      (hs.2.1.trans h)
  have hχ' := pow_le_pow_left₀ (inv_nonneg.mpr (hn.le.trans hu)) hχ 2
  linarith only [hχ',hl]

theorem allowance_rate (hC : 0 ≤ C) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s →
      Charges.w (betaC-s) (radius 455 t) (radius 445 t) ≤ M / B t →
      allowance C t (betaC-s) ≤ (67+112*betaC+3*C*(M+1))*relative t/B t := by
  filter_upwards [price_time,width_top.eventually_ge_atTop 1,diagonal_small] with t ht ha hd s hs hw
  have h := ht s hs
  have hγ : 0 ≤ betaC-s := sub_nonneg.mpr (hs.2.1.trans h.valid.2.1.le)
  have hδ := h.w_small ha
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast] at hδ
  have he : toll t ≤ relative t / B t := hδ.2
  have htoll : 0 ≤ toll t := (one_div_pos.mpr (pow_pos h.valid.pos _)).le
  have hv : 0 ≤ relative t := div_nonneg (zero_le_one.trans ha) h.valid.pos.le
  have h₁ := (hd s hs).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hw hδ.1)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg hC hv))
  have h₃ := mul_le_mul (show 112*(betaC-s)+3 ≤ 112*betaC+3 by linarith only [hs.1])
    he htoll (by have := critical_point_bounds.1; positivity)
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  ring

theorem relative_inv_sqrt :
    ∀ᶠ t in 𝓝[>] 0, relative t ≤ (√(B t))⁻¹ := by
  filter_upwards [relative_square 1,PalmEstimate.bubble_atTop.eventually_gt_atTop 0]
    with t h hb
  rw [one_mul] at h
  rw [← one_div,le_div_iff₀ (sqrt_pos.mpr hb)]
  have hz : (relative t * √(B t))^2 ≤ 1 := by rw [mul_pow,sq_sqrt hb.le]; exact h
  nlinarith only [hz,sq_nonneg (relative t * √(B t) - 1)]

theorem g_precise_of_prices
    (hp : ∃ C:ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))),
      ∀ᶠ S : Finset Site in atTop, PricesAt C t (betaC-s) hγ hs S)
    (hw : ∃ M:ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s →
      Charges.w (betaC-s) (radius 455 t) (radius 445 t) ≤ M / B t) :
    ∃ K:ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))),
      ∀ᶠ S : Finset Site in atTop, ∀ a b : S, maxRadius a.val ≤ radius 350 t →
      maxRadius b.val ≤ radius 350 t →
      let γ := betaC-s
      |g γ - Charges.w γ (radius 395 t) (radius 385 t) *
        (Cylinder.palmWeights hγ hs 0).avg (farTest t γ a b)| ≤ K*relative t / B t := by
  obtain ⟨C,hC,hp⟩ := hp
  obtain ⟨M,hM,hw⟩ := hw
  refine ⟨67+112*betaC+3*C*(M+1),by have := critical_point_bounds.1; positivity,?_⟩
  filter_upwards [hp,hw,allowance_rate (M := M) hC,response] with t h₁ h₂ h₃ h₄ s h hγ hs
  filter_upwards [h₁ s h hγ hs,h₄ s h.1 h.2.1 hγ hs] with S hx hy a b ha hb
  exact (hy C hC hx a b ha hb).trans (h₃ s h (h₂ s h))

theorem g_exterior_of_prices
    (hp : ∃ C:ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))),
      ∀ᶠ S : Finset Site in atTop, PricesAt C t (betaC-s) hγ hs S)
    (hw : ∃ M:ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s →
      Charges.w (betaC-s) (radius 455 t) (radius 445 t) ≤ M / B t) :
    ∃ K:ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, Window t s →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))),
      ∀ᶠ S : Finset Site in atTop, ∀ a b : S, maxRadius a.val ≤ radius 350 t →
      maxRadius b.val ≤ radius 350 t →
      let γ := betaC-s
      |g γ - Charges.w γ (radius 395 t) (radius 385 t) *
        (Cylinder.palmWeights hγ hs 0).avg (fun Q =>
          exterior S γ (Charges.retain 0 ↑(box (radius 330 t)) Q) a b (wall t))| ≤
          K*(√(B t))⁻¹ / B t := by
  obtain ⟨K,hK,h⟩ := g_precise_of_prices hp hw
  refine ⟨K,hK,?_⟩
  filter_upwards [h,relative_inv_sqrt,PalmEstimate.bubble_atTop.eventually_gt_atTop 0]
    with t hh hr hb s hs hγ hsum
  filter_upwards [hh s hs hγ hsum] with S hx a b ha hb'
  exact (hx a b ha hb').trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hK.le) hb.le)

end
end IsingLattice.Gest
