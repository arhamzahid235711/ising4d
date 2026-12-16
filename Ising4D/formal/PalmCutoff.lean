import Ising4D.formal.PalmArmGap
import Ising4D.formal.SlidingInfrared
import Ising4D.formal.RoughUpper

/-!
# Integer cutoffs at temperature βc − t

The two radii are the integer parts of t^(-1/2)T^(-100) and
t^(-1/2)T^2. All constants in this file are independent of t.
The near radius only uses the elementary susceptibility lower bound.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}

def rho (t : ℝ) := rounded (T t/2 - 100*log (T t))

def farRadius (t : ℝ) := rounded (T t/2 + 2*log (T t))

def CutoffRange (t : ℝ) : Prop :=
  0 < t ∧ t < betaC ∧ 8 ≤ T t ∧ 1 ≤ log (T t) ∧ 404*log (T t) ≤ T t

theorem CutoffRange.eventually : ∀ᶠ t in 𝓝[>] 0, CutoffRange t := by
  filter_upwards [eventual_logSize_lower ordered_nonempty,T_atTop.eventually_ge_atTop 8,
    (tendsto_log_atTop.comp T_atTop).eventually_ge_atTop 1,
    T_atTop.eventually (eventually_power (show (0:ℝ)<1/2 by norm_num) 808)]
    with t ht h₁ h₂ h₃
  refine ⟨ht.1,ht.2.1,h₁,h₂,?_⟩
  have hp : 0 < T t := by linarith
  have h₄ := log_le_rpow_div hp.le (show (0:ℝ)<1/2 by norm_num)
  have h₅ := mul_le_mul_of_nonneg_right h₃ (rpow_pos_of_pos hp ((1:ℝ)/2)).le
  rw [← rpow_add hp,add_halves,rpow_one] at h₅
  linarith only [h₄,h₅]

theorem CutoffRange.pos (h : CutoffRange t) : 0 < T t := by linarith only [h.2.2.1]

theorem CutoffRange.subcritical (h : CutoffRange t) :
    0 ≤ betaC-t ∧ betaC-t ≤ betaC ∧ Summable (G (betaC-t)) :=
  ⟨sub_nonneg.mpr h.2.1.le,sub_le_self _ h.1.le,
    summable_of_lt_betaC (sub_nonneg.mpr h.2.1.le) (sub_lt_self _ h.1)⟩

theorem CutoffRange.rho_eq (h : CutoffRange t) :
    rho t = ⌊t^(-(1:ℝ)/2) / (T t)^100⌋₊ := by
  have he : exp (100*log (T t)) = (T t)^100 := by
    rw [show (100:ℝ) = ↑(100:ℕ) by norm_num,exp_nat_mul,exp_log h.pos]
  rw [rho,rounded,exp_sub,he,rpow_def_of_pos h.1]
  have ht : T t/2 = log t*(-1/2) := by rw [T,one_div,log_inv]; ring
  rw [ht]

theorem CutoffRange.far_eq (h : CutoffRange t) :
    farRadius t = ⌊t^(-(1:ℝ)/2) * (T t)^2⌋₊ := by
  have he : exp (2*log (T t)) = (T t)^2 := by rw [two_mul,exp_add,exp_log h.pos,sq]
  rw [farRadius,rounded,exp_add,he,rpow_def_of_pos h.1]
  have ht : T t/2 = log t*(-1/2) := by rw [T,one_div,log_inv]; ring
  rw [ht]

theorem CutoffRange.logs (h : CutoffRange t) :
    2 ≤ rho t ∧ 2*rho t ≤ farRadius t ∧ T t/4 ≤ log (rho t) ∧
    log (farRadius t) - log (rho t) ≤ 103*log (T t) := by
  obtain ⟨_,_,ht,hu,hv⟩ := h
  obtain ⟨hr,h₁,h₂⟩ := rounded_log (show 1 ≤ T t/2-100*log (T t) by linarith)
  obtain ⟨hf,h₃,h₄⟩ := rounded_log (show 1 ≤ T t/2+2*log (T t) by linarith)
  unfold rho farRadius
  refine ⟨hr,?_,by linarith only [h₁,hv,hu],by linarith only [h₁,h₄,hu]⟩
  have h₂' := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  exact_mod_cast ratio_from_log (show 0 < rounded (T t/2-100*log (T t)) by omega)
    (show 0 < rounded (T t/2+2*log (T t)) by omega) (show (0:ℝ)<2 by norm_num)
    (by linarith only [h₂,h₃,h₂',hu])

theorem exp_clock (ht : 0 < t) : exp (T t/2)^2 * t = 1 := by
  rw [sq,← exp_add,add_halves,T,exp_log (by positivity),div_mul_cancel₀ _ ht.ne']

theorem CutoffRange.near (h : CutoffRange t) : (rho t:ℝ)^2*t ≤ 1/T t := by
  have hp := h.pos
  have ht := h.1
  have h₁ : (rho t:ℝ) ≤ exp (T t/2-100*log (T t)) := Nat.floor_le (exp_pos _).le
  have he : exp (100*log (T t)) = (T t)^100 := by
    rw [show (100:ℝ) = ↑(100:ℕ) by norm_num,exp_nat_mul,exp_log hp]
  rw [exp_sub,he] at h₁
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2) ht.le).trans ?_
  rw [div_pow,div_mul_eq_mul_div,exp_clock ht,← pow_mul]
  apply one_div_le_one_div_of_le hp
  simpa only [pow_one] using pow_le_pow_right₀
    (show 1 ≤ T t by linarith only [h.2.2.1]) (show (1:ℕ) ≤ 100*2 by norm_num)

theorem CutoffRange.terminal (h : CutoffRange t) :
    (rho t:ℝ)^2 ≤ 8*chi (betaC-t) := by
  have hs := (div_le_iff₀ (show 0 < 8*t by have := h.1; positivity)).mp (chi_lower h.1 h.2.1)
  have hu := one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num)
    (show 1 ≤ T t by linarith only [h.2.2.1])
  apply (mul_le_mul_right h.1).mp
  linarith only [h.near,hs,hu]

theorem CutoffRange.far (h : CutoffRange t) : (T t)^4 ≤ 4*(farRadius t:ℝ)^2*t := by
  have hp := h.pos
  have ht := h.1
  have he : exp (T t/2 + 2*log (T t)) = exp (T t/2) * (T t)^2 := by
    rw [exp_add,two_mul,exp_add,exp_log hp,sq]
  have hf : 1 ≤ (farRadius t:ℝ) := by
    exact_mod_cast show 1 ≤ farRadius t by have := h.logs; omega
  have hx : exp (T t/2 + 2*log (T t)) < (farRadius t:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : exp (T t/2) * (T t)^2 ≤ 2*(farRadius t:ℝ) := by linarith only [he,hf,hx]
  have hy := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2) ht.le
  linarith only [hy,congrArg (fun y => y*(T t)^4) (exp_clock ht)]

theorem rho_log_top : Tendsto (fun t => log (rho t)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [CutoffRange.eventually,T_atTop.eventually_ge_atTop (4*x)] with t h ht
  linarith only [ht,h.logs.2.2.1]

end
end IsingLattice.PalmEstimate
