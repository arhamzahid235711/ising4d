import Ising4D.formal.BoundedCuts

/-!
# Numerical budgets for two detector windows

Every successive ratio within a detector is at least T⁵⁰. Its outer
radius has log at most T, including the two-step margin. The large
gap assumption is used only in the displayed powers. The resulting
costs are uniform over the full signed-test windows.
-/

namespace IsingLattice.FreeEndpoint
noncomputable section
open Filter Thermal IsingCurrent.Detector
open scoped Topology

variable {β θ B I X : ℝ} {m n : ℕ} {C : Cut}

theorem lower_ready (hβ : 0 ≤ β) (h : β ≤ θ) (hr : CrossingReady θ B n) :
    CrossingReady β B n := by
  refine ⟨hr.large,hr.log_one,fun v hv => ?_⟩
  exact (mul_le_mul_of_nonneg_right (G_mono (mul_nonneg (Real.exp_pos _).le hβ)
    (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) v)
    (by positivity : 0 ≤ (n:ℝ)^12)).trans (hr.tail v hv)

/-- The two internal sections are exactly the ones used by the
neutral crossing estimate after integer rounding of the radii. -/
structure CutRatios (X : ℝ) (C : Cut) : Prop where
  first : (C.m:ℝ) * X^50 ≤ C.l
  second : (C.l:ℝ) * X^50 ≤ C.M
  third : (C.M:ℝ) * X^50 ≤ C.R
  left : C.u = 2*C.l
  right : C.v = C.M/2
  outer : Real.log ((C.R:ℝ)+2) ≤ X

theorem ratio_gap (hX : 32 ≤ X) (h : (m:ℝ)*X^50 ≤ n) : 32*m ≤ n := by
  have h1 : 1 ≤ X := by linarith only [hX]
  have h2 : 32 ≤ X^50 := hX.trans (by
    simpa using pow_le_pow_right₀ h1 (by norm_num : (1:ℕ)≤50))
  exact_mod_cast (show (32:ℝ)*m ≤ n from (mul_le_mul_of_nonneg_right h2
    (Nat.cast_nonneg m)).trans (by rwa [mul_comm]))

theorem CutRatios.ready (h : CutRatios X C) (hX : 32 ≤ X)
    (hu : ∀ m : ℕ, X ≤ (m:ℝ) → CrossingReady β B m) (hc : X ≤ (C.m:ℝ)) :
    Ready β B C := by
  have h1 := hc.trans (Nat.cast_le.mpr C.ml.le)
  have h2 := h1.trans (Nat.cast_le.mpr (C.lu.trans (C.uv.trans C.vM)))
  exact ⟨hu _ hc,hu _ h1,hu _ h2,ratio_gap hX h.first,ratio_gap hX h.second,h.left,h.right⟩

theorem log_bound (h : Real.log ((n:ℝ)+2) ≤ X) : crossingLog n ≤ X^8 :=
  pow_le_pow_left₀ (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n])) h 8

theorem ratio_bound (hX : 1 ≤ X) (hn : 0 < n) (h : (m:ℝ)*X^50 ≤ n) :
    (m:ℝ)/n ≤ 1/X^50 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h

theorem cross_small (hX : 1 ≤ X)
    (hb : neutralFactor B I ≤ X) (hm : m ≤ n) (hn : 0 < n)
    (hu : crossingLog n ≤ X^8) (h : (m:ℝ)*X^50 ≤ n) :
    crossRate B I m n ≤ 1/X^8 := by
  have hp := zero_lt_one.trans_le hX
  have h1 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n))
    (ratio_bound hX hn h) 2
  have h2 := mul_le_mul ((crossingLog_mono hm).trans hu) hu
    (crossingLog_pos _).le (by positivity)
  have h3 := mul_le_mul h1 h2 (mul_nonneg (crossingLog_pos _).le (crossingLog_pos _).le)
    (by positivity)
  have h4 := mul_le_mul hb h3 (mul_nonneg (sq_nonneg _)
    (mul_nonneg (crossingLog_pos _).le (crossingLog_pos _).le)) hp.le
  calc
    _ = neutralFactor B I * (((m:ℝ)/n)^2 * (crossingLog m*crossingLog n)) := by
      unfold crossRate
      rw [div_pow]
      ring
    _ ≤ _ := h4.trans (by
      rw [show X*((1/X^50)^2*(X^8*X^8)) = 1/X^83 by field_simp; ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hX
        (by norm_num : (8:ℕ)≤83)))

theorem path_small (hX : 1 ≤ X) (hn : 0 < n) (hu : crossingLog n ≤ X^8)
    (h : (m:ℝ)*X^50 ≤ n) : pathProfile m n ≤ 1/X^9 := by
  have hp := zero_lt_one.trans_le hX
  have h1 : Real.sqrt ((m:ℝ)/n) ≤ 1/X^25 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,one_pow,←pow_mul]
    exact ratio_bound hX hn h
  unfold pathProfile
  exact (mul_le_mul (pow_le_pow_left₀ (crossingLog_pos _).le hu 2)
    h1 (Real.sqrt_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

theorem CutRatios.cross (h : CutRatios X C) (hX : 1 ≤ X) (hb : neutralFactor B I ≤ X) :
    crossRate B I C.m C.l ≤ 1/X^8 ∧ crossRate B I C.l C.M ≤ 1/X^8 := by
  have hl := C.lu.trans (C.uv.trans C.vM)
  have hp := lt_of_le_of_lt (Nat.zero_le C.m) C.ml
  have hu := (crossingLog_mono C.MR).trans (log_bound h.outer)
  exact ⟨cross_small hX hb C.ml.le hp ((crossingLog_mono hl).trans hu) h.first,
    cross_small hX hb hl (hp.trans_le hl) hu h.second⟩

theorem CutRatios.path (h : CutRatios X C) (hX : 1 ≤ X) :
    pathProfile C.M C.R ≤ 1/X^9 :=
  path_small hX ((lt_of_le_of_lt (Nat.zero_le _) C.ml).trans_le (through_cut C))
    (log_bound h.outer) h.third

end
end IsingLattice.FreeEndpoint
