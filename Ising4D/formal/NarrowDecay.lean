import Ising4D.formal.NarrowScale

/-!
# Scalar budgets for the last windows

Only nonnegative quantities are used as error bounds. Rapid means
bounded by every inverse integer power of the thermal clock. Poly
means bounded by one fixed integer power. Constants are absorbed by
taking a sufficiently small temperature deficit.
-/

namespace IsingLattice.Narrow

noncomputable section

open Filter Real Thermal PalmEstimate
open scoped Topology

variable {f g : ℝ → ℝ} {a b c : ℝ}

def Poly (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∀ᶠ t in 𝓝[>] 0, 0 ≤ f t ∧ f t ≤ T t ^ n

def Rapid (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ᶠ t in 𝓝[>] 0, 0 ≤ f t ∧ f t * T t ^ n ≤ 1

theorem Poly.const (ha : 0 ≤ a) : Poly (fun _ => a) := by
  refine ⟨1,?_⟩
  filter_upwards [T_atTop.eventually_ge_atTop a] with t h
  exact ⟨ha,by simpa only [pow_one]⟩

theorem Poly.clock : Poly T := by
  refine ⟨1,?_⟩
  filter_upwards [CutoffRange.eventually] with t h
  exact ⟨h.pos.le,by simp⟩

theorem Poly.bound (hg : Poly g) (h : ∀ᶠ t in 𝓝[>] 0, 0 ≤ f t ∧ f t ≤ g t) : Poly f := by
  obtain ⟨n,hn⟩ := hg
  exact ⟨n,(h.and hn).mono fun _ hh => ⟨hh.1.1,hh.1.2.trans hh.2.2⟩⟩

theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun t => f t * g t) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨n+m,?_⟩
  filter_upwards [hn,hm] with t a b
  exact ⟨mul_nonneg a.1 b.1,(mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)).trans_eq
    (pow_add _ _ _).symm⟩

theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun t => f t + g t) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨max n m + 1,?_⟩
  filter_upwards [hn,hm,T_atTop.eventually_ge_atTop 2] with t a b h
  have h1 : 1 ≤ T t := by linarith
  have h2 := a.2.trans (pow_le_pow_right₀ h1 (le_max_left n m))
  have h3 := b.2.trans (pow_le_pow_right₀ h1 (le_max_right n m))
  refine ⟨add_nonneg a.1 b.1,?_⟩
  rw [pow_succ]
  apply (add_le_add h2 h3).trans
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left h (a.1.trans h2)

theorem Poly.pow (hf : Poly f) (n : ℕ) : Poly (fun t => f t ^ n) := by
  obtain ⟨m,hm⟩ := hf
  refine ⟨m*n,?_⟩
  filter_upwards [hm] with t h
  exact ⟨pow_nonneg h.1 _,(pow_le_pow_left₀ h.1 h.2 n).trans_eq (pow_mul _ _ _).symm⟩

theorem Poly.bubble : Poly B := by
  have hp := coarse_budget Sliding.infrared
  apply ((Poly.const (show 0 ≤ 3*bubbleBudget irCost by
    exact mul_nonneg (by norm_num) hp.le)).mul Poly.clock).bound
  filter_upwards [CutoffRange.eventually,coarse_upper Sliding.infrared] with t h hu
  exact ⟨zero_le_one.trans (h.clock_bounds.1.trans h.clock_bounds.2.1),hu.2.1⟩

theorem Rapid.poly (h : Rapid f) : Poly f := by
  refine ⟨0,?_⟩
  simpa only [pow_zero,mul_one] using h 0

theorem Rapid.bound (hg : Rapid g) (h : ∀ᶠ t in 𝓝[>] 0, 0 ≤ f t ∧ f t ≤ g t) : Rapid f := by
  intro n
  filter_upwards [hg n,h,CutoffRange.eventually] with t a b ht
  exact ⟨b.1,(mul_le_mul_of_nonneg_right b.2 (pow_nonneg ht.pos.le n)).trans a.2⟩

theorem Rapid.add (hf : Rapid f) (hg : Rapid g) : Rapid (fun t => f t + g t) := by
  intro n
  filter_upwards [hf (n+1),hg (n+1),T_atTop.eventually_ge_atTop 2] with t a b ht
  refine ⟨add_nonneg a.1 b.1,?_⟩
  apply (mul_le_mul_right (show 0 < T t by linarith)).mp
  rw [mul_assoc,← pow_succ,add_mul]
  linarith only [a.2,b.2,ht]

theorem Rapid.mul (hf : Rapid f) (hg : Poly g) : Rapid (fun t => f t * g t) := by
  obtain ⟨m,hm⟩ := hg
  intro n
  filter_upwards [hf (m+n),hm,CutoffRange.eventually] with t a b ht
  refine ⟨mul_nonneg a.1 b.1,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right b.2 (pow_nonneg ht.pos.le n)).trans_eq
       (pow_add _ _ _).symm) a.1).trans a.2

theorem Poly.mul_rapid (hf : Poly f) (hg : Rapid g) : Rapid (fun t => f t * g t) := by
  simpa only [mul_comm (g _) (f _)] using hg.mul hf

theorem Rapid.sqrt (hf : Rapid f) : Rapid (fun t => √(f t)) := by
  intro n
  filter_upwards [hf (n*2),CutoffRange.eventually] with t a ht
  have h := Real.sqrt_le_sqrt a.2
  rw [pow_mul,Real.sqrt_mul a.1,sqrt_sq (pow_nonneg ht.pos.le n),sqrt_one] at h
  exact ⟨Real.sqrt_nonneg _,h⟩

theorem Rapid.exp (ha : 0 < a) (hc : 0 < c) :
    Rapid (fun t => Real.exp (-(a*T t ^ c))) := by
  intro n
  filter_upwards [CutoffRange.eventually,log_small ((n:ℝ)/a) hc] with t ht h
  have hp := ht.pos
  refine ⟨(Real.exp_pos _).le,?_⟩
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  rw [div_mul_eq_mul_div,div_le_iff₀ ha,mul_comm (_ ^ _) a] at h
  rw [← Real.log_le_log_iff (pow_pos hp n) (Real.exp_pos _),Real.log_pow,Real.log_exp]
  exact h

theorem Rapid.radius_ratio (ha : 0 < a) (hab : a < b) :
    Rapid (fun t => (radius b t:ℝ)/radius a t) := by
  apply (Rapid.exp (half_pos (sub_pos.mpr hab)) (show (0:ℝ)<1/100 by norm_num)).bound
  filter_upwards [radius_bounds ha,radius_bounds (ha.trans hab),radius_gap ha hab] with t h k hg
  have hp : 0 < (radius a t:ℝ) := by exact_mod_cast show 0 < radius a t by have := h.1; omega
  have hq : 0 < (radius b t:ℝ) := by exact_mod_cast show 0 < radius b t by have := k.1; omega
  refine ⟨by positivity,?_⟩
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_div hq.ne' hp.ne',Real.log_exp]
  change _ ≤ -((b-a)/2 * width t)
  linarith only [hg.trans (min_le_left _ _)]

theorem Rapid.square (h : Rapid f) : Rapid (fun t => f t ^ 2) := by
  simpa only [sq] using h.mul h.poly

theorem Rapid.small (h : Rapid f) (c : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, c*f t ≤ 1 := by
  filter_upwards [h 1,T_atTop.eventually_ge_atTop c] with t a hc
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hc a.1).trans (by simpa only [pow_one] using a.2)

theorem Rapid.relative (h : Rapid f) :
    ∀ᶠ t in 𝓝[>] 0, f t ≤ Narrow.relative t := by
  filter_upwards [h 1,CutoffRange.eventually,width_top.eventually_ge_atTop 1] with t a ht hw
  rw [Narrow.relative,le_div_iff₀ ht.pos]
  exact (by simpa only [pow_one] using a.2 : f t * T t ≤ 1).trans hw

end
end IsingLattice.Narrow
