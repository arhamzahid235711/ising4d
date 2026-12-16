import Ising4D.formal.GridPrices

/-!
# Choosing an integer moment order and absorbing every price

With D = 2^K and K^3 bands, take the K-th moment and a cap A K².
A is an absolute constant. It is chosen before K, the temperature,
the two meshes and the deleted graphs. The final estimate pays only
half the geometric exponent for the polynomial prefactors.
-/

namespace IsingLattice.Grid

noncomputable section

open Real Filter
open scoped Topology

def capFactor : ℝ := 1 + 36*markCost + (log 2)⁻¹

def cap (K : ℕ) : ℝ := capFactor * (K:ℝ)^2

def decay (K : ℕ) : ℝ := exp (-(K:ℝ)/capFactor)

def discount (K : ℕ) : ℝ := exp (-(K:ℝ)/(2*capFactor))

theorem capFactor_large : 1 ≤ capFactor := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hw := markCost_pos
  unfold capFactor
  linarith only [hw,inv_pos.mpr hl]

theorem capFactor_pos : 0 < capFactor := zero_lt_one.trans_le capFactor_large

theorem capFactor_moment : 36 * markCost ≤ capFactor := by
  unfold capFactor
  linarith only [inv_pos.mpr (log_pos (by norm_num : (1:ℝ) < 2))]

theorem decay_pos (K : ℕ) : 0 < decay K := exp_pos _

theorem decay_le (K : ℕ) : decay K ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) capFactor_pos.le)

theorem capFactor_base : 1/2 < exp (-1/capFactor) := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hw := markCost_pos
  have h₁ : (log 2)⁻¹ < capFactor := by unfold capFactor; linarith
  have h₂ : 1 / capFactor < log 2 := by
    apply (div_lt_iff₀ capFactor_pos).mpr
    simpa only [mul_inv_cancel₀ hl.ne'] using mul_lt_mul_of_pos_left h₁ hl
  rw [← log_lt_log_iff (by norm_num : (0:ℝ) < 1/2) (exp_pos _), log_exp,
    one_div,log_inv,neg_div]
  linarith only [h₂]

theorem absorb {b r : ℝ} (hr : 0 ≤ r) (h : r < exp b) (a : ℝ) (p : ℕ) :
    ∀ᶠ K : ℕ in atTop, a*(K:ℝ)^p*r^K ≤ exp ((K:ℝ)*b) := by
  have he := exp_pos b
  have hx := tendsto_pow_const_mul_const_pow_of_lt_one p (div_nonneg hr he.le)
    ((div_lt_one he).mpr h)
  have ht : Tendsto (fun K : ℕ => a*((K:ℝ)^p*(r/exp b)^K)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hx.const_mul a
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with K hK
  rw [exp_nat_mul]
  rw [div_pow,← mul_div_assoc,← mul_div_assoc] at hK
  rw [mul_assoc]
  exact ((div_lt_one (by positivity)).mp hK).le

theorem absorb_decay {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) (a : ℝ) (p : ℕ) :
    ∀ᶠ K : ℕ in atTop, a*(K:ℝ)^p*r^K ≤ decay K := by
  filter_upwards [absorb hr (hr'.trans_lt capFactor_base) a p] with K hK
  exact hK.trans_eq (congrArg exp (by ring : (K:ℝ)*(-1/capFactor) = -K/capFactor))

theorem constant_decay (a : ℝ) :
    ∀ᶠ K : ℕ in atTop, a / ((2:ℕ)^K:ℕ) ≤ decay K := by
  filter_upwards [absorb_decay (by norm_num : (0:ℝ) ≤ 1/2) le_rfl a 0] with K hK
  simpa only [Nat.cast_pow,Nat.cast_ofNat,pow_zero,mul_one,one_mul,one_div,inv_pow,div_eq_mul_inv] using hK

theorem half_decay (a : ℝ) :
    ∀ᶠ K : ℕ in atTop, a / ((2:ℕ)^K:ℕ) ≤ decay K / 2 := by
  filter_upwards [constant_decay (2*a)] with K hK
  rw [mul_div_assoc] at hK
  linarith only [hK]

theorem price_decay (B C c P : ℝ) :
    ∀ᶠ K : ℕ in atTop, 2 * cap K * (1/4:ℝ)^K +
      bulkPrice B C c P (cap K) (K^3) / ((2:ℕ)^K:ℕ) ≤ decay K := by
  have h₁ := absorb_decay (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (8*capFactor) 2
  have h₂ := constant_decay (4 * bulkPrice B C c P 0 0)
  have h₃ := absorb_decay (by norm_num : (0:ℝ) ≤ 1/2) le_rfl
    (4 * capFactor * (2 * neutralFactor B C)) 2
  have h₄ := absorb_decay (by norm_num : (0:ℝ) ≤ 1/2) le_rfl
    (4 * neutralFactor B C * (markCost*2)) 3
  filter_upwards [h₁,h₂,h₃,h₄] with K h₁ h₂ h₃ h₄
  unfold cap bulkPrice
  unfold bulkPrice at h₂
  rw [one_div,inv_pow] at h₃ h₄
  simp only [Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv] at h₂ ⊢
  linarith only [h₁,h₂,h₃,h₄]

theorem discount_le :
    ∀ᶠ K : ℕ in atTop, 121 * (((K^3:ℕ):ℝ)+1)^4 * decay K ≤ discount K := by
  have hA := capFactor_pos
  have h₁ : exp (-1/capFactor) < exp (-1/(2*capFactor)) := by
    apply exp_lt_exp.mpr
    apply (div_lt_div_iff₀ hA (by positivity)).mpr
    linarith
  have ht := absorb (exp_pos _).le h₁ (121*2^4) 12
  filter_upwards [ht,eventually_ge_atTop 1] with K hK hk
  have hh : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h₂ : (K:ℝ)^3+1 ≤ 2*K^3 := by linarith only [one_le_pow₀ hh (n := 3)]
  have hu : 121 * (((K^3:ℕ):ℝ)+1)^4 ≤ 121 * 2^4 * (K:ℝ)^12 := by
    push_cast
    linarith only [pow_le_pow_left₀ (by positivity) h₂ 4]
  apply (mul_le_mul_of_nonneg_right hu (decay_pos K).le).trans
  unfold decay discount
  rw [show -(K:ℝ)/capFactor = K*(-1/capFactor) by ring,
    show -(K:ℝ)/(2*capFactor) = K*(-1/(2*capFactor)) by ring,exp_nat_mul]
  exact hK

end
end IsingLattice.Grid
