import Ising4D.formal.RateTime
import Ising4D.formal.NarrowGrid

/-!
# A later mark with one or two displaced poles

The accepted set checks all four legs at the new point. For one
displaced pole the two labels x and y agree. All estimates below
use full-lattice spin functions at deficit s and radii determined
at the earlier deficit t.
-/

namespace IsingLattice.Charges

noncomputable section

open Real Filter Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical Topology

def shiftedGood (β η : ℝ) (x y a b : Site) (p A : ℕ) (v : Site) : Prop :=
  eligible β η p A (v-a) ∧ eligible β η p A (v-b) ∧
    eligible β η p A (v-x) ∧ eligible β η p A (v-y)

namespace Shifted

variable {t s : ℝ}

structure Scale (t s : ℝ) : Prop where
  time : PriceTime t s
  cut : CutoffRange s
  large : 100 ≤ T t
  cost : 8*irCost^2 ≤ T t
  short : 1 ≤ radius 405 t
  inner : radius 402 t + 1 ≤ radius 400 t
  space : radius 405 t + radius 402 t ≤ radius 350 t
  gap : (radius 405 t:ℝ)*T t^40 ≤ radius 402 t
  far : T t^40 ≤ farRadius s

theorem scale : ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → Scale t s := by
  filter_upwards [price_time,price_region,T_atTop.eventually_ge_atTop 100,
      T_atTop.eventually_ge_atTop (8*irCost^2),
      radius_bounds (a:=405) (by norm_num),
      Temperature.radius_lt (a:=400) (b:=402) (by norm_num) (by norm_num),
      Temperature.radius_lt (a:=402) (b:=405) (by norm_num) (by norm_num),
      radius_order (a:=350) (b:=402) (by norm_num) (by norm_num) 2,
      radius_power (a:=402) (b:=405) (by norm_num) (by norm_num) 40,
      earlier_distance 402 (by norm_num)] with t ht hr h₁ h₂ hp h₃ h₄ h₅ hg hf s hs
  have hl := hp.1
  have hu : 1 ≤ (radius 405 t:ℝ) := by exact_mod_cast (show 1 ≤ radius 405 t by omega)
  refine ⟨ht s hs,(hr s hs).cut,h₁,h₂,by omega,by omega,by omega,hg,?_⟩
  exact ((le_mul_of_one_le_left (by positivity) hu).trans hg).trans
    (Nat.cast_le.mpr (hf s hs.1 hs.2.1))

theorem Scale.pos (h : Scale t s) : 0 < T t := h.time.valid.pos

theorem Scale.small (h : Scale t s) : 0 < radius 405 t := h.short

theorem Scale.positive (h : Scale t s) : 0 < radius 402 t := by
  have := h.pos
  have := h.small
  exact_mod_cast (show (0:ℝ) < radius 402 t from lt_of_lt_of_le (by positivity) h.gap)

theorem Scale.power (h : Scale t s) : T t ≤ T t ^ 40 :=
  le_self_pow₀ h.time.one (by decide)

theorem Scale.remote (h : Scale t s) : 100 ≤ farRadius s := by
  exact_mod_cast h.large.trans (h.power.trans h.far)

theorem Scale.largeIR (h : Scale t s) : 1 ≤ irCost :=
  (Sliding.infrared_at h.cut.subcritical.1 (sub_le_self _ h.cut.1.le)).one_le h.cut.subcritical.1

theorem Scale.ir (h : Scale t s) : InfraredMajorant (betaC-s) irCost :=
  Sliding.infrared_at h.cut.subcritical.1 (sub_le_self _ h.cut.1.le)

theorem Scale.ir_le (h : Scale t s) : irCost ≤ T t := by
  nlinarith only [h.largeIR,h.cost]

theorem Scale.adequacy (h : Scale t s) : 1/T t^8 ≤ threshold s := by
  have hu : T s ≤ 4 * T t := by linarith only [h.time.window.2.2,h.pos]
  rw [threshold,div_le_div_iff₀ (pow_pos h.pos _) (pow_pos h.cut.pos _),one_mul,← mul_pow]
  exact pow_le_pow_left₀ h.cut.pos.le hu _

/-- A pair of spin functions with the denominator at the displaced pole,
before conditioning on either current. -/
def weighted (β : ℝ) (a x v : Site) : ℝ :=
  G β (v-a) * (G β (v-x) / G β x)

def basic (β : ℝ) (a x v : Site) : ℝ :=
  G β (v-a) + G β (v-x)

def kernel (z : Site) : ℝ := ((1+(maxRadius z:ℝ))^2)⁻¹

def smallLeg (A : ℕ) (z : Site) : ℝ := if z ∈ box A then kernel z else 0

def weak (A : ℕ) (a x v : Site) : ℝ := smallLeg A (v-a) + smallLeg A (v-x)

def good (t s : ℝ) (a x v : Site) : Prop :=
  eligible (betaC-s) (1/T t^80) (radius 405 t) (farRadius s ^ 2) (v-a) ∧
  eligible (betaC-s) (1/T t^80) (radius 405 t) (farRadius s ^ 2) (v-x)

structure Leg (t s : ℝ) (a x : Site) (f : Site → ℝ) : Prop where
  near : l1 a ≤ 1
  upper : maxRadius x ≤ farRadius s
  nonneg : ∀ v, 0 ≤ f v
  major : ∀ v, f v ≤ T t^10 * basic (betaC-s) a x v
  low : ∀ v, v-a ∈ box (farRadius s ^ 2) → v-x ∈ box (farRadius s ^ 2) →
    ¬ (adequate (betaC-s) (1/T t^80) (v-a) ∧ adequate (betaC-s) (1/T t^80) (v-x)) →
    f v ≤ T t^10 * (1/T t^80) * weak (farRadius s ^ 2) a x v

end Shifted
end
end IsingLattice.Charges
