import Ising4D.formal.SquareDecay

/-!
# The local inverse at a fixed fraction of the temperature clock

Sliding compares radius exp(T/512) with the retained pole cutoff.
Monotonicity in temperature is used only in the direction that
increases this smaller bubble. All estimates are uniform in s.
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

def sqTransfer := 2*(1+512*relativeCost)

theorem sqTransfer_pos : 0 < sqTransfer := by
  have := relativeCost_nonneg; unfold sqTransfer; positivity

theorem SquareScales.bubble (h : SquareScales t) (hs : s ≤ t)
    (ht : CutoffRange t)
    (hh : B t ≤ 2 * bubble (G (betaC-t)) (sqRadius t)) :
    B t ≤ sqTransfer * bubble (G (betaC-s)) (sqLow t) := by
  obtain ⟨ha,hc,_⟩ := ht.subcritical
  have hp := h.T_pos
  have hl : 0 < log (sqLow t) := (by positivity : 0 < T t/1024).trans_le h.lower₁
  have hr : 2*sqLow t ≤ sqRadius t := by
    have := h.test; have := h.last; have := h.clear; have := h.room; omega
  have h₁ : log (sqRadius t) - log (sqLow t) ≤ 512 * log (sqLow t) := by
    linarith only [h.lower₁,h.hi,hl]
  have h₂ : 0 ≤ IsingLattice.bubble (G (betaC-t)) (sqLow t) :=
    zero_le_one.trans (bubble_one _ (G_zero ha) _)
  have h₃ : Slide (betaC-t) relativeCost := Sliding.slide ha hc
  have h₄ := (h₃ h.low hr).trans
    (mul_le_mul_of_nonneg_left h₁ (mul_nonneg relativeCost_nonneg h₂))
  have h₅ := inner_mono ha (sub_le_sub_left hs betaC) (sqLow t)
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₅ sqTransfer_pos.le))
  apply le_of_mul_le_mul_right _ hl
  unfold sqTransfer
  linarith only [h₄]

theorem square_mean : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0,
    ∀ s, Window t s → meanReciprocal (betaC-s) (sqLow t) ≤ C/B t := by
  obtain ⟨A,hA,h⟩ := lower_tail (by norm_num : (0:ℝ)≤3/2) (by norm_num)
  let L := max 0 (momentBudget A 1 (3/2))
  have hL : 0 ≤ L := le_max_left _ _
  refine ⟨L * sqTransfer,mul_nonneg hL sqTransfer_pos.le,?_⟩
  filter_upwards [square_scales,CutoffRange.eventually,shell_half (by norm_num : (0:ℝ)<360),
    eventually_prefix (CutoffRange.eventually.and h),bubble_atTop.eventually_ge_atTop 1]
    with t ht hc hh he hb s hs
  obtain ⟨hs',hl⟩ := he s ⟨hs.1,hs.2.1⟩
  obtain ⟨hβ,_,hg⟩ := hs'.subcritical
  have h₁ := zero_lt_one.trans_le (bubble_one _ (G_zero hβ) (sqLow t))
  have h₂ := ht.bubble hs.2.1 hc hh
  have h₃ := meanReciprocal_le hβ hg h₁ hA (by norm_num : (1:ℝ)<3/2) (hl (sqLow t))
  refine h₃.trans ((div_le_div_of_nonneg_right (le_max_right 0 _) h₁.le).trans ?_)
  rw [div_le_div_iff₀ h₁ (zero_lt_one.trans_le hb),mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ hL

def sqLocal (K t s : ℝ) := squareInverse (betaC-s) K (sqPrice t) (sqLow t) (sqTest t)

theorem square_inverse (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0,
    ∀ s, Window t s → 0 ≤ sqLocal K t s ∧ sqLocal K t s ≤ C/B t := by
  obtain ⟨A,hA,he⟩ := square_mean
  refine ⟨A+1,by positivity,?_⟩
  filter_upwards [price_time,he,sq_path_error hK 2] with t ht h hp s hs
  have h₁ := ht s hs
  have hβ := sub_nonneg.mpr (hs.2.1.trans h₁.valid.2.1.le)
  have h₂ := (mul_le_mul_of_nonneg_left (h₁.mono.trans h₁.clock) hp.1).trans hp.2
  unfold sqLocal squareInverse
  rw [add_assoc,add_div]
  exact ⟨add_nonneg (meanReciprocal_nonneg hβ _) hp.1,
    add_le_add (h s hs) ((le_div_iff₀ (zero_lt_one.trans_le h₁.large)).mpr h₂)⟩

end
end IsingLattice.Thermal.Physical
