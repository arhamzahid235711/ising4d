import Ising4D.formal.FullPrice
import Ising4D.formal.NarrowStep
import Ising4D.formal.PhysicalStep

/-!
# Small mark windows in a last annulus

Use a separate clock T/8 for both radii around a remote mark, with a
third, smaller radius for the inverse moment. The large pin tests still
use the original clock T. This buys an exponentially small interference
cost from a second visit or an old hole near a new mark.
-/

namespace IsingLattice.Narrow
noncomputable section

open Filter Real Thermal Grid PalmEstimate
open scoped Topology

variable {a b t : ℝ} {f : ℝ → ℝ}

def micro (t : ℝ) : ℝ := Real.exp (-(T t / 8))

theorem micro_time (t : ℝ) : T (micro t) = T t / 8 := by
  rw [T,one_div,log_inv,micro,log_exp,neg_neg]

theorem micro_zero : Tendsto micro (𝓝[>] 0) (𝓝[>] 0) := by
  have h : Tendsto (fun t => -(T t / 8)) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp (T_atTop.atTop_div_const (by norm_num : (0:ℝ)<8))
  exact tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp h,
    Eventually.of_forall fun _ => Real.exp_pos _⟩

theorem Rapid.micro (h : Rapid f) : Rapid (fun t => f (Narrow.micro t)) := by
  intro n
  filter_upwards [micro_zero.eventually (h (n+1)),
    (T_atTop.comp micro_zero).eventually_ge_atTop ((8:ℝ)^n),CutoffRange.eventually] with t h₁ h₂ ht
  refine ⟨h₁.1,le_trans (mul_le_mul_of_nonneg_left ?_ h₁.1) h₁.2⟩
  rw [pow_succ]
  have h₃ : 0 ≤ T (Narrow.micro t) := by rw [micro_time]; exact div_nonneg ht.pos.le (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (pow_nonneg h₃ n))
  change T t ^ n ≤ T (Narrow.micro t)^n * 8^n
  rw [← mul_pow,micro_time,div_mul_cancel₀ _ (by norm_num : (8:ℝ)≠0)]

theorem Poly.micro (h : Poly f) : Poly (fun t => f (Narrow.micro t)) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  filter_upwards [micro_zero.eventually hn,CutoffRange.eventually] with t h' ht
  exact ⟨h'.1,h'.2.trans (pow_le_pow_left₀ (by rw [micro_time]; linarith only [ht.pos])
    (by rw [micro_time]; linarith only [ht.pos]) _)⟩

def smallRadius (a t : ℝ) := radius a (micro t)

theorem micro_bounds (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, 2 ≤ smallRadius a t ∧ T t/32 ≤ log (smallRadius a t) ∧
      log (smallRadius a t) ≤ T t/16 := by
  filter_upwards [micro_zero.eventually (radius_bounds ha)] with t h
  refine ⟨h.1,?_,?_⟩ <;> unfold smallRadius <;>
    linarith only [h.2.2.2.1,h.2.2.2.2.1,micro_time t]

theorem Rapid.micro_ratio (ha : 0 < a) (hb : 0 < b) :
    Rapid (fun t => (smallRadius a t:ℝ)^2 / radius b t) := by
  apply (Rapid.exp (show (0:ℝ) < 1/8 by norm_num) zero_lt_one).bound
  filter_upwards [micro_bounds ha,radius_bounds hb] with t h k
  have hp : 0 < (smallRadius a t:ℝ) := by
    exact_mod_cast (show 0 < smallRadius a t by have := h.1; omega)
  have hq : 0 < (radius b t:ℝ) := by exact_mod_cast show 0 < radius b t by have := k.1; omega
  refine ⟨by positivity,?_⟩
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_div (by positivity) hq.ne',log_exp,
    log_pow,rpow_one]
  push_cast
  linarith only [h.2.2,k.2.2.2.1]

theorem micro_order (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, n * smallRadius a t ≤ radius b t := by
  filter_upwards [(Rapid.micro_ratio ha hb).small n,micro_bounds ha,radius_bounds hb]
    with t hh h k
  have hp : 1 ≤ (smallRadius a t:ℝ) := by exact_mod_cast (show 1 ≤ smallRadius a t by have := h.1; omega)
  have hq : 0 < (radius b t:ℝ) := by exact_mod_cast show 0 < radius b t by have := k.1; omega
  rw [← mul_div_assoc,div_le_iff₀ hq,one_mul] at hh
  exact_mod_cast (mul_le_mul_of_nonneg_left (le_self_pow₀ hp (by norm_num : (2:ℕ) ≠ 0))
    (Nat.cast_nonneg (α:=ℝ) n)).trans hh

theorem Rapid.noise (ha : 0 < a) (hb : 0 < b) :
    Rapid (fun t => Narrow.noise irCost (smallRadius a t) (radius b t)) := by
  apply ((Poly.const (show 0 ≤ (3:ℝ)^4 * (2*irCost) by have := irCost_pos; positivity)).mul_rapid
    (Rapid.micro_ratio ha hb).square).bound
  filter_upwards [micro_bounds ha,radius_bounds hb] with t h k
  have hp : 1 ≤ (smallRadius a t:ℝ) := by exact_mod_cast (show 1 ≤ smallRadius a t by have := h.1; omega)
  have hq : 0 < (radius b t:ℝ) := by exact_mod_cast show 0 < radius b t by have := k.1; omega
  have hc := irCost_pos
  unfold Narrow.noise
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (3*(smallRadius a t:ℝ))^4 * (2 * (irCost / (radius b t:ℝ)^2)) := by
      gcongr <;> linarith only [hp]
    _ = _ := by ring

theorem Rapid.slab (ha : 0 < a) (hb : 0 < b) :
    Rapid (fun t => stripBudget irCost (smallRadius a t) (radius b t)) := by
  apply ((Poly.const (show 0 ≤ 6000*irCost^2 by positivity)).mul_rapid
    (Rapid.micro_ratio ha hb)).bound
  filter_upwards [micro_bounds ha] with t h
  have hp : 1 ≤ (smallRadius a t:ℝ) := by exact_mod_cast (show 1 ≤ smallRadius a t by have := h.1; omega)
  unfold stripBudget
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : 1 + (smallRadius a t:ℝ) ≤ 2 * (smallRadius a t:ℝ)^2 := by nlinarith only [hp]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg irCost)]

end
end IsingLattice.Narrow
