import Ising4D.formal.NarrowCosts

/-!
# Omitted marks at last-scale temperatures

The finite retained set has upper radius farRadius. Its cardinality
does not enter the weak-leg cost. The boundary strip is smaller than
every inverse clock power. The two tails and weak arms together cost
at most a constant times T^(-3).
-/

namespace IsingLattice.Narrow

noncomputable section

open Filter Real Thermal PalmEstimate
open scoped Topology

variable {t a b c K : ℝ} {f g : ℝ → ℝ}

def stripTerm (a b c t : ℝ) : ℝ :=
  1000*(radius c t:ℝ)*(radius a t:ℝ)^3*(irCost/(radius b t:ℝ)^2)^2

theorem Rapid.strip (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : 4*b < c+3*a) :
    Rapid (stripTerm a b c) := by
  have hd := sub_pos.mpr h
  have hi := irCost_pos
  apply ((Poly.const (show 0 ≤ 1000*irCost^2 by positivity)).mul_rapid
    (Rapid.exp (half_pos hd) (show (0:ℝ)<1/100 by norm_num))).bound
  filter_upwards [radius_bounds ha,radius_bounds hb,radius_bounds hc,
    width_top.eventually_ge_atTop (8/(c+3*a-4*b))] with t ha' hb' hc' ht
  have hl : 0 < (radius a t:ℝ) := by exact_mod_cast show 0 < radius a t by have := ha'.1; omega
  have hp : 0 < (radius b t:ℝ) := by exact_mod_cast show 0 < radius b t by have := hb'.1; omega
  have hn : 0 < (radius c t:ℝ) := by exact_mod_cast show 0 < radius c t by have := hc'.1; omega
  have hu := (div_le_iff₀ hd).mp ht
  unfold stripTerm
  refine ⟨by positivity,?_⟩
  rw [show 1000*(radius c t:ℝ)*(radius a t:ℝ)^3*(irCost/(radius b t:ℝ)^2)^2 =
      1000*irCost^2*((radius c t:ℝ)*(radius a t:ℝ)^3/(radius b t:ℝ)^4) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_div (by positivity) (by positivity),Real.log_mul hn.ne' (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp]
  push_cast
  change _ ≤ -((c+3*a-4*b)/2*width t)
  linarith only [hu,ha'.2.2.1,hb'.2.1,hc'.2.2.1]

def binCount (t : ℝ) : ℕ := ⌈T t / log 2⌉₊

theorem bin_cover (ht : CutoffRange t) : 0 < farRadius t ∧ farRadius t ≤ 2^binCount t := by
  have hp : 0 < farRadius t := by have := ht.logs.1; have := ht.logs.2.1; omega
  have h₂ := Real.log_pos (show 1 < (2:ℝ) by norm_num)
  have hx : 1 ≤ T t/2 + 2*log (T t) := by linarith only [ht.2.2.1,ht.2.2.2.1]
  have hf : log (farRadius t) ≤ T t/2+2*log (T t) := (rounded_log hx).2.2
  have hg : T t / log 2 ≤ (binCount t:ℝ) := Nat.le_ceil _
  have hz : (farRadius t:ℝ) ≤ 2^binCount t := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    linarith only [hf,(div_le_iff₀ h₂).mp hg,ht.2.2.2.2,ht.2.2.2.1]
  exact ⟨hp,by exact_mod_cast hz⟩

def weakCost : ℝ := 81 + 625*((log 2)⁻¹+1) + 3*bubbleBudget irCost

theorem weakCost_pos : 0 < weakCost := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have hk : 0 < bubbleBudget irCost := coarse_budget Sliding.infrared
  unfold weakCost
  positivity

theorem weak_leg (ht : CutoffRange t) (hB : B t ≤ 3*bubbleBudget irCost*T t) :
    threshold t*(81 + 625*(binCount t:ℝ) + B t) ≤ 4^8*weakCost/(T t)^3 := by
  have hp := ht.pos
  have h1 : 1 ≤ T t := by linarith only [ht.2.2.1]
  have hu : (binCount t:ℝ) < T t * (log 2)⁻¹ + 1 := by
    rw [← div_eq_mul_inv]
    exact Nat.ceil_lt_add_one (div_nonneg hp.le (log_pos (by norm_num : 1 < (2:ℝ))).le)
  have hb : 81 + 625*(binCount t:ℝ) + B t ≤ weakCost * T t := by
    unfold weakCost
    linarith only [hu,hB,h1]
  refine (mul_le_mul_of_nonneg_left hb (threshold_pos hp).le).trans ?_
  rw [threshold,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := pow_le_pow_right₀ h1 (show (4:ℕ) ≤ 8 by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ 4^8 * weakCost by have := weakCost_pos; positivity)]

theorem far_leg (ht : CutoffRange t)
    (hχ : t*chi (betaC-t) ≤ 8*bubbleBudget irCost*T t) :
    irCost/(farRadius t:ℝ)^2*chi (betaC-t) ≤ farCost/(T t)^3 := by
  have hp := ht.pos
  have hf := (bin_cover ht).1
  have hγ := ht.subcritical
  have hχ' := chi_pos hγ.1 hγ.2.2
  have hi := irCost_pos
  have h₀ := ht.1
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_right (mul_pos hp h₀)).mp
  have h := mul_le_mul_of_nonneg_left ht.far
    (show 0 ≤ irCost*chi (betaC-t)*t by positivity)
  have h' := mul_le_mul_of_nonneg_left hχ
    (show 0 ≤ 4*irCost*(farRadius t:ℝ)^2*t by positivity)
  unfold farCost
  linarith only [h,h']

def omitCost := 2*farCost + 4^8*weakCost

theorem omission (a b c : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, priceDiscard (betaC-t) irCost (threshold t)
      (radius a t) (radius b t) (radius c t) (farRadius t) (binCount t) ≤
      stripTerm a b c t + omitCost/(T t)^3 := by
  filter_upwards [CutoffRange.eventually,coarse_upper Sliding.infrared] with t ht h
  rw [priceDiscard,stripTerm,omitCost,add_div,mul_div_assoc]
  apply add_le_add le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_left (far_leg ht h.1) zero_le_two)
    (weak_leg ht h.2.1)

theorem Rapid.budget (h : Rapid f) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, f t + K/(T t)^3 ≤ Narrow.relative t / B t := by
  have hx := ((Poly.bubble.mul_rapid h).mul Poly.clock).small 2
  have hk : 0 < bubbleBudget irCost := coarse_budget Sliding.infrared
  filter_upwards [CutoffRange.eventually,coarse_upper Sliding.infrared,hx,
    T_atTop.eventually_ge_atTop (6*max 0 K*bubbleBudget irCost),
    width_top.eventually_ge_atTop 1] with t ht hu hf he hw
  have hp := ht.pos
  have hb := zero_lt_one.trans_le (ht.clock_bounds.1.trans ht.clock_bounds.2.1)
  have hu' : B t ≤ 3*bubbleBudget irCost*T t := hu.2.1
  have hz : 2*K*B t ≤ (T t)^2 := by
    linarith only [mul_le_mul (le_max_right 0 K) hu' hb.le (le_max_left _ _),
      mul_le_mul_of_nonneg_right he hp.le]
  rw [le_div_iff₀ hb,Narrow.relative,le_div_iff₀ hp]
  have he' : 2 * (K/(T t)^3 * B t) * T t ≤ 1 := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hz hp.le]
  linarith only [hf,he',hw]

end
end IsingLattice.Narrow
