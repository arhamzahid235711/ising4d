import Ising4D.formal.PhysicalMesh

/-!
# A comparison between two subcritical temperatures

These are hypotheses on the physical, untruncated, infinite-volume
observables. The quadratic increment and the inverse square root allow
summation on the exact bubble mesh. No lower bound on Bg is required.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Real
open scoped Topology

def U (t : ℝ) := B t * g (betaC-t)
def V (t : ℝ) := q (betaC-t)
def inc (t s : ℝ) := B s / B t - 1
def loss (t s : ℝ) := g (betaC-t) * (B s - B t)
def budget (t s : ℝ) := inc t s ^ 2 + (√(B t))⁻¹

def Window (t s : ℝ) : Prop := 0 < s ∧ s ≤ t ∧ T s ≤ 3/2*T t

/-- The two inequalities differ in the placement of the normalizer.
In particular the second is additive even when the interaction is small. -/
structure Step (C t s : ℝ) : Prop where
  thermal : |V s / V t - 1 + loss t s| ≤ C * budget t s
  quartic : B s * |g (betaC-s) - g (betaC-t)*(1-3*loss t s)| ≤ C * budget t s

def Comparisons : Prop := ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → Step C t s

def tick (i : ℕ) : ℝ := (i:ℝ)⁻¹
def change (i : ℕ) := inc (sample i) (sample (i+1))

variable {i : ℕ} {C b t s : ℝ}

theorem tick_pos (hi : 1 ≤ i) : 0 < tick i := by
  have : 0 < (i:ℝ) := by exact_mod_cast hi
  exact inv_pos.mpr this

theorem tick_drop (hi : 1 ≤ i) : tick i ^ 2 ≤ 2 * (tick i - tick (i+1)) ∧
    tick i - tick (i+1) ≤ tick i ^ 2 := by
  have h : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hp := zero_lt_one.trans_le h
  unfold tick
  rw [Nat.cast_succ]
  constructor <;> field_simp <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;>
    nlinarith

theorem tick_top : Tendsto tick atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.inv_tendsto_atTop

theorem tick_square (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun i => tick (i+N)^2) := by
  apply IsingFlow.summable_drift (X := fun i => 2*tick (i+N)) (e := fun _ => 0)
    (fun _ => mul_nonneg zero_le_two (tick_pos (by omega)).le)
    (fun _ => sq_nonneg _) (fun _ => le_rfl) summable_zero
  intro i
  rw [Nat.add_right_comm,add_zero,← mul_sub]
  exact (tick_drop (by omega : 1 ≤ i+N)).1

theorem change_size (hi : 1 ≤ i) (h₁ : Level i (sample i))
    (h₂ : Level (i+1) (sample (i+1))) :
    4*tick i ≤ change i ∧ change i ≤ 15*tick i := by
  have h : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hp := zero_lt_one.trans_le h
  unfold change inc tick
  rw [h₁.2.2,h₂.2.2,Nat.cast_succ]
  have h₂' : (i:ℝ) ≤ (i:ℝ)^2 := le_self_pow₀ h (by norm_num)
  have h₃ : (i:ℝ)^2 ≤ (i:ℝ)^3 := pow_le_pow_right₀ h (by norm_num)
  have h₄ : (i:ℝ)^3 ≤ (i:ℝ)^4 := pow_le_pow_right₀ h (by norm_num)
  constructor <;> field_simp <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;>
    linarith only [h,h₂',h₃,h₄]

theorem inc_bounds (h₁ : Level i (sample i))
    (h₂ : Level (i+1) (sample (i+1))) (hl : sample (i+1) ≤ s) (hu : s ≤ sample i) :
    0 ≤ inc (sample i) s ∧ inc (sample i) s ≤ change i := by
  have hb := h₁.2.1.trans (half_le_self critical_point_bounds.1.le)
  have hpos : 0 < B (sample i) := by
    have hβ := sub_nonneg.mpr hb
    have hG := summable_of_lt_betaC hβ (sub_lt_self _ h₁.1)
    rw [B,infiniteBubble]
    exact (show 0 < (G (betaC-sample i) 0)^2 by rw [G_zero hβ]; norm_num).trans_le
      ((G_sq_summable hβ hG).le_tsum 0 fun _ _ => sq_nonneg _)
  exact ⟨sub_nonneg.mpr ((one_le_div hpos).mpr (B_anti (h₂.1.trans_le hl) hu hb)),
    sub_le_sub (div_le_div_of_nonneg_right (B_anti h₂.1 hl (hu.trans hb))
      hpos.le) le_rfl⟩

theorem loss_eq (hp : 0 < B t) : loss t s = inc t s * U t := by
  unfold loss inc U
  field_simp
  ring

theorem budget_le (h : Level i (sample i)) (hd : 0 ≤ inc (sample i) s)
    (hu : inc (sample i) s ≤ 15*tick i) : budget (sample i) s ≤ 226*tick i^2 := by
  have he : √(B (sample i)) = (i:ℝ)^2 := by
    rw [h.2.2,show (4:ℕ) = 2*2 by decide,pow_mul,sqrt_sq (sq_nonneg _)]
  rw [budget,he,← inv_pow]
  unfold tick at *
  linarith only [pow_le_pow_left₀ hd hu 2]

theorem Step.thermal_defect (h : Step C t s) (hp : 0 < B t) :
    |V s / V t - 1 + inc t s * U t| ≤ C * budget t s := by
  rw [← loss_eq hp]
  exact h.thermal

theorem Step.quartic_defect (h : Step C t s) (hp : 0 < B t) (hp' : 0 < B s)
    (hU : 0 ≤ U t) (hC : U t ≤ 4) :
    |U s - U t - inc t s * U t * (1 - 3*U t)| ≤ (C+48) * budget t s := by
  have he : B s = (1+inc t s)*B t := by
    unfold inc
    field_simp
  have ha : U s - U t - inc t s * U t * (1-3*U t) =
      B s * (g (betaC-s) - g (betaC-t)*(1-3*loss t s)) - 3*(inc t s)^2 * U t^2 := by
    rw [loss_eq hp,U,U,he]
    ring
  rw [ha]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hp',abs_of_nonneg
    (by positivity : (0:ℝ) ≤ 3*inc t s^2*U t^2)]
  rw [add_mul]
  apply add_le_add h.quartic
  have hb : inc t s^2 ≤ budget t s := le_add_of_nonneg_right (by positivity)
  linarith only [hb,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hC 2)
    (sq_nonneg (inc t s))]

end
end IsingLattice.Thermal.Physical
