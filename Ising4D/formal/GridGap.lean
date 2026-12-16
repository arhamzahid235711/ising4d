import Ising4D.formal.GridThermal
import Ising4D.formal.PalmGap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Fitting both arrays into the prescribed logarithmic gap

The grid order is floor(gap^(1/4)/8). The factor eight leaves room
to enlarge the inside to the fixed lower cutoff even for bounded
original observation sets.
-/

namespace IsingLattice.Grid

noncomputable section

open Real Filter PalmEstimate
open scoped Classical Topology

def order (δ : ℝ) : ℕ := ⌊δ^((1:ℝ)/4) / 8⌋₊

def decayRate : ℝ := 1 / (32*capFactor)

theorem decayRate_pos : 0 < decayRate := by
  have := capFactor_pos
  unfold decayRate
  positivity

variable {δ A ε J : ℝ} {M m l K : ℕ}

theorem order_lower (h : 16 ≤ δ^((1:ℝ)/4)) :
    δ^((1:ℝ)/4) ≤ 16*(order δ:ℝ) := by
  have h₁ := Nat.lt_floor_add_one (δ^((1:ℝ)/4) / 8)
  unfold order
  linarith only [h,h₁]

theorem order_upper (h : 0 ≤ δ) :
    20*(order δ:ℝ)^4 ≤ δ := by
  have he := Nat.floor_le (by positivity : 0 ≤ δ^((1:ℝ)/4) / 8)
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (order δ) (α := ℝ)) he 4
  rw [div_pow,← rpow_mul_natCast h] at hh
  norm_num at hh
  linarith only [hh,h]

theorem order_discount (h : 16 ≤ δ^((1:ℝ)/4)) :
    discount (order δ) ≤ exp (-(decayRate*δ^((1:ℝ)/4))) := by
  have hA := capFactor_pos
  rw [discount,decayRate,exp_le_exp,neg_div,neg_le_neg_iff]
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left (order_lower h) hA.le]

theorem order_room (hm : 0 < m) (hM : 0 < M)
    (h₁ : 0 ≤ δ) (h₂ : 1 ≤ order δ)
    (hgap : δ/2 ≤ log M - log m) :
    (2^(order δ))^(8*(order δ)^3+2)*m ≤ M := by
  let K := order δ
  have hK : (1:ℝ) ≤ K := by exact_mod_cast h₂
  have h₃ : log ((2^(K:ℕ))^(8*K^3+2)*m:ℕ) ≤ log (M:ℝ) := by
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ (8*(K:ℝ)^3+2)*K by positivity)
    have hu := le_self_pow₀ hK (by decide : 4 ≠ 0)
    have he : 20*(K:ℝ)^4 ≤ δ := order_upper h₁
    linarith only [hh,hu,hgap,he]
  exact Nat.cast_le.mp ((log_le_log_iff (by positivity) (by positivity)).mp h₃)

/-- Enlarge the inner cutoff without changing the order selected
from the original gap. -/
theorem max_room (hl : 0 < l) (hM : 0 < M)
    (hlarge : log m ≤ log M / 2)
    (h₁ : 0 ≤ logGap l M) (h₂ : 1 ≤ order (logGap l M)) :
    (2^order (logGap l M))^(8*order (logGap l M)^3+2)*max l m ≤ M := by
  apply order_room (lt_of_lt_of_le hl (le_max_left _ _)) hM h₁ h₂
  have h₃ : logGap l M ≤ log M - log l := min_le_left _ _
  have h₄ : logGap l M ≤ log M / 2 := min_le_right _ _
  rcases le_total l m with he|he
  · rw [max_eq_right he]
    linarith only [hlarge,h₄,h₁]
  · rw [max_eq_left he]
    linarith only [h₃,h₁]

theorem order_growth (hA : 0 < A) (hε : 0 < ε) {C : ℝ} (hC : 0 < C) (K₀ : ℕ) :
    ∀ᶠ J : ℝ in atTop, ∀ δ : ℝ, J^ε ≤ A*δ →
      16 ≤ δ^((1:ℝ)/4) ∧ K₀ ≤ order δ ∧ 2*C*log J ≤ order δ * log 2 := by
  let a := A^((1:ℝ)/4)
  have ha : 0 < a := by unfold a; positivity
  have hs : 0 < ε/4 := by positivity
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he := (isLittleO_log_rpow_atTop hs).bound (by positivity : 0 < log 2/(32*C*a))
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop hs).eventually (eventually_ge_atTop (16*a*((K₀:ℝ)+1))),he]
    with J hJ hg hu δ hδ
  have hJ' := zero_lt_one.trans_le hJ
  have hd : 0 < δ := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hδ) hA.le
  have hm : J^(ε/4) ≤ a * δ^((1:ℝ)/4) := by
    rw [show ε/4 = ε*((1:ℝ)/4) by ring,rpow_mul hJ'.le]
    exact (rpow_le_rpow (by positivity) hδ (by norm_num : 0 ≤ (1:ℝ)/4)).trans_eq
      (mul_rpow hA.le hd.le)
  have h₁ : 16*((K₀:ℝ)+1) ≤ δ^((1:ℝ)/4) := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hg.trans hm]
  have h₂ : 16 ≤ δ^((1:ℝ)/4) := by
    linarith only [h₁,Nat.cast_nonneg (α := ℝ) K₀]
  refine ⟨h₂,Nat.le_floor (by linarith only [h₁,Nat.cast_nonneg (α := ℝ) K₀]),?_⟩
  rw [norm_of_nonneg (log_nonneg hJ),norm_of_nonneg
    (by positivity : 0 ≤ J^(ε/4))] at hu
  have h₃ := hu.trans (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left (order_lower h₂) ha.le)) (by positivity))
  rw [div_mul_eq_mul_div] at h₃
  have h₄ := (le_div_iff₀ (by positivity)).mp h₃
  apply le_of_mul_le_mul_left _ ha
  linarith only [h₄]

theorem log_envelope (hM : 1 ≤ M) (hJ : 3 ≤ log M) :
    1+log (2+(M:ℝ)) ≤ (log M)^2 := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h := log_le_log (by positivity) (show 2+(M:ℝ) ≤ 3*M by linarith)
  rw [log_mul (by norm_num) (by positivity)] at h
  nlinarith only [hJ,h,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

theorem order_power {C : ℝ} (hC : 16 ≤ C) (hM : 1 ≤ M) (hJ : 3 ≤ log M)
    (hu : 2*C*log (log M) ≤ K * log 2) :
    Separation (2^K) M ∧ log (2+(M:ℝ))^C ≤ ((2^K:ℕ):ℝ) := by
  have hL := log_nonnegative M
  have hc : 0 ≤ C := by linarith
  have hj : 0 < log M := by linarith
  have he : (1+log (2+(M:ℝ)))^C ≤ ((2^K:ℕ):ℝ) := by
    apply (rpow_le_rpow (by positivity) (log_envelope hM hJ) hc).trans
    push_cast
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow (by positivity),log_pow,log_pow]
    push_cast
    linarith only [hu]
  refine ⟨⟨by exact Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩,
    (rpow_le_rpow hL (le_add_of_nonneg_left zero_le_one) hc).trans he⟩
  apply le_trans _ he
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hL) (by exact_mod_cast hC)

end
end IsingLattice.Grid
