import Ising4D.formal.LatticeCollar
import Ising4D.formal.EndpointMass
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Integrating a pointwise infrared bound in four dimensions

Only the pointwise estimate at the largest coupling is used.  The
logarithmic upper bound on the spin bubble involves the actual full
susceptibility, with no prescribed temperature dependence.
-/

namespace IsingLattice
noncomputable section
open Finset Filter Real
open scoped Topology

variable {β γ A : ℝ}

theorem InfraredMajorant.lower (h : InfraredMajorant γ A)
    (hβ : 0 ≤ β) (hle : β ≤ γ) : InfraredMajorant β A :=
  fun x => (mul_le_mul_of_nonneg_right (G_mono hβ hle x) (sq_nonneg _)).trans (h x)

theorem InfraredMajorant.one_le (h : InfraredMajorant β A) (hβ : 0 ≤ β) :
    1 ≤ A := by
  simpa [G_zero hβ] using h 0

theorem InfraredMajorant.outside (h : InfraredMajorant β A) (hβ : 0 ≤ β)
    {r : ℕ} {x : Site} (hx : x ∉ box r) : (r : ℝ)^2 * G β x ≤ A := by
  have hr : (r : ℝ) ≤ (maxRadius x : ℝ) :=
    Nat.cast_le.mpr (lt_of_not_ge (fun hh => hx (maxRadius_le.mp hh))).le
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by linarith : (r : ℝ) ≤ 1 + (maxRadius x : ℝ)) 2) (G_nonneg hβ x)).trans (h x)

theorem InfraredMajorant.shell (h : InfraredMajorant β A) (hβ : 0 ≤ β)
    {r : ℕ} (hr : 0 < r) :
    bubble (G β) (2*r) - bubble (G β) r ≤ 625 * A^2 := by
  let S := box (2*r) \ box r
  have hsum : ∑ x ∈ S, G β x ^ 2 = bubble (G β) (2*r) - bubble (G β) r :=
    eq_sub_iff_add_eq.mpr (sum_sdiff (box_mono (by omega)))
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hc : (S.card : ℝ) ≤ (5 * (r : ℝ))^4 := by
    have h₁ : S.card ≤ (box (2*r)).card := card_le_card sdiff_subset
    rw [box_card] at h₁
    have h₂ : S.card ≤ (5*r)^4 := h₁.trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast h₂
  rw [← hsum, ← mul_le_mul_left (show 0 < (r : ℝ)^4 by positivity), mul_sum]
  calc
    _ ≤ ∑ _x ∈ S, A^2 := sum_le_sum fun x hx => by
      rw [show (r : ℝ)^4 = ((r : ℝ)^2)^2 by ring, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (G_nonneg hβ _))
        (h.outside hβ (mem_sdiff.mp hx).2) 2
    _ = (S.card : ℝ) * A^2 := by simp
    _ ≤ (5 * (r : ℝ))^4 * A^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by ring

theorem InfraredMajorant.dyadic (h : InfraredMajorant β A) (hβ : 0 ≤ β) (n : ℕ) :
    bubble (G β) (2^n) ≤ 81 + 625 * A^2 * n := by
  induction n with
  | zero =>
    have hx : ∑ x ∈ box 1, G β x ^ 2 ≤ ∑ _x ∈ box 1, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      simpa using pow_le_pow_left₀ (G_nonneg hβ x) (G_le_one hβ x) 2
    simpa [bubble, box_card] using hx
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ]
    linarith only [ih, h.shell hβ (pow_pos (by decide : 0 < (2:ℕ)) n)]

/-- A bound on the entire tail of the spin bubble by a row sum.
The temperature is held fixed for this infinite-volume step. -/
theorem InfraredMajorant.tail (h : InfraredMajorant β A) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (r : ℕ) :
    (r : ℝ)^2 * (infiniteBubble β - bubble (G β) r) ≤ A * chi β := by
  have hA := zero_le_one.trans (h.one_le hβ)
  have hh : Tendsto (fun S : Finset Site => ∑ x ∈ S, G β x ^ 2)
      atTop (𝓝 (infiniteBubble β)) := (G_sq_summable hβ hs).hasSum
  apply le_of_tendsto ((hh.sub_const (bubble (G β) r)).const_mul ((r : ℝ)^2))
  filter_upwards [eventually_ge_atTop (box r)] with S hS
  have hsum : ∑ x ∈ S \ box r, G β x ^ 2 =
      ∑ x ∈ S, G β x ^ 2 - bubble (G β) r :=
    eq_sub_iff_add_eq.mpr (sum_sdiff hS)
  rw [← hsum, mul_sum]
  calc
    _ ≤ ∑ x ∈ S \ box r, A * G β x := sum_le_sum fun x hx => by
      rw [pow_two (G β x), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.outside hβ (mem_sdiff.mp hx).2) (G_nonneg hβ x)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun x _ => G_nonneg hβ x)) hA

def bubbleBudget (A : ℝ) : ℝ := 81 + A + 625 * A^2 * (1 + 1 / log 2)

theorem bubbleBudget_pos (hA : 0 ≤ A) : 0 < bubbleBudget A := by
  have := log_pos (by norm_num : (1:ℝ) < 2)
  unfold bubbleBudget
  positivity

/-- Paper §3, the first stage of the rough upper bound. -/
theorem InfraredMajorant.bubble_log_chi (h : InfraredMajorant β A) (hβ : 0 ≤ β)
    (hs : Summable (G β)) :
    infiniteBubble β ≤ bubbleBudget A * (1 + log (chi β)) := by
  let n := ⌈log (chi β) / log 2⌉₊
  have hA := zero_le_one.trans (h.one_le hβ)
  have hp := chi_pos hβ hs
  have hl := log_nonneg (chi_ge_one hβ hs)
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hn : chi β ≤ ((2:ℕ)^n : ℕ) := by
    push_cast
    apply (log_le_log_iff hp (by positivity)).mp
    rw [log_pow]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hr : 1 ≤ (((2:ℕ)^n : ℕ) : ℝ) := (chi_ge_one hβ hs).trans hn
  have hg : infiniteBubble β - bubble (G β) (2^n) ≤ A := by
    apply (mul_le_mul_left (show 0 < (((2:ℕ)^n : ℕ) : ℝ)^2 by positivity)).mp
    exact (h.tail hβ hs (2^n)).trans (by
      rw [mul_comm A]
      exact mul_le_mul_of_nonneg_right (hn.trans (by nlinarith only [hr])) hA)
  have hu : (n : ℝ) ≤ log (chi β) / log 2 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hl h2.le)).le
  have hn' : (n : ℝ) ≤ (1 + 1 / log 2) * (1 + log (chi β)) := by
    rw [div_eq_mul_inv] at hu
    rw [one_div]
    linarith only [hu, hl, inv_pos.mpr h2]
  unfold bubbleBudget
  linarith only [hg,h.dyadic hβ n,mul_le_mul_of_nonneg_left hn' (sq_nonneg A),
     hl,mul_nonneg hA hl]

end
end IsingLattice
