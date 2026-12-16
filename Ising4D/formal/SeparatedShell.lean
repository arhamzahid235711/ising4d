import Ising4D.formal.SeparatedEndpoint
import Ising4D.formal.LossWeight

/-!
# A logarithmic bound for separated bubbles

The inner cutoff r is at least one and comparable to the measured
distance R. Sum a bounded cost per dyadic shell up to a radius
sufficient to pay the remaining tail by one susceptibility row.
The estimate uses the full free spin limit and is independent of
the susceptibility exponent.
-/

namespace IsingLattice.Spectral

noncomputable section

open Real Finset PalmEstimate Charges
open scoped Classical

variable {β R I : ℝ} {r : ℕ}

def logFactor (β R : ℝ) := 1 + max 0 (log (chi β/R^2))

def logBudget (I : ℝ) := 64*I + 625*I^2 * (1 + 1/log 2)

theorem logFactor_one (β R : ℝ) : 1 ≤ logFactor β R :=
  le_add_of_nonneg_right (le_max_left _ _)

theorem bubble_shells (hβ : 0 ≤ β) (hir : InfraredMajorant β I)
    (hr : 0 < r) (n : ℕ) :
    bubble (G β) (2^n*r) - bubble (G β) r ≤ 625*I^2*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := hir.shell hβ (show 0 < 2^n*r by positivity)
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    linarith only [hh,ih]

theorem bubble_separated_tail (hβ : 0 ≤ β) (hs : Summable (G β))
    (hir : InfraredMajorant β I) (hR : 0 < R) (hr : 0 < r) (hl : R ≤ 8*(r:ℝ)) :
    infiniteBubble β - bubble (G β) r ≤ logBudget I * logFactor β R := by
  let L := max 0 (log (chi β/R^2))
  let n := ⌈L / log 2⌉₊
  have hL : 0 ≤ L := le_max_left _ _
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hh := chi_pos hβ hs
  have hI := zero_le_one.trans (hir.one_le hβ)
  have hn : chi β/R^2 ≤ (2:ℝ)^n := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    exact (le_max_right _ _).trans ((div_le_iff₀ h2).mp (Nat.le_ceil _))
  have hu : (n:ℝ) ≤ (1+1/log 2)*logFactor β R := by
    have hw : (n : ℝ) ≤ L / log 2 + 1 := (Nat.ceil_lt_add_one (div_nonneg hL h2.le)).le
    change _ ≤ (1+1/log 2)*(1+L)
    rw [div_eq_mul_inv] at hw
    rw [one_div]
    linarith only [hw,hL,inv_pos.mpr h2]
  have hb : chi β ≤ 64*((((2^n*r : ℕ)):ℝ))^2 := by
    push_cast
    have hv := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=n)
    exact ((div_le_iff₀ (by positivity)).mp hn).trans
      ((mul_le_mul (le_self_pow₀ hv (by decide : 2 ≠ 0)) (pow_le_pow_left₀ hR.le hl 2)
        (sq_nonneg _) (by positivity)).trans_eq (by ring))
  have he : infiniteBubble β - bubble (G β) (2^n*r) ≤ 64*I := by
    apply (mul_le_mul_left (show 0 < (((2^n*r:ℕ):ℝ))^2 by positivity)).mp
    exact (hir.tail hβ hs _).trans
      ((mul_le_mul_of_nonneg_left hb hI).trans_eq (by ring))
  have hk := mul_le_mul_of_nonneg_left hu (show 0 ≤ 625*I^2 by positivity)
  have hc := le_mul_of_one_le_right hI (logFactor_one β R)
  unfold logBudget
  linarith only [hk,hc,he,bubble_shells hβ hir hr n]

end
end IsingLattice.Spectral
