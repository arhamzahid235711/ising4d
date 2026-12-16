import Ising4D.formal.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Axial self-reference forces growth of the four-dimensional spin bubble

The paper calls the input "axialproduct". We first prove a deterministic
telescoping inequality. The lattice corollary uses the actual four-dimensional
box sum. The hypotheses on the axial spin values and the MMS comparison are
explicit. They are not obtained from this deterministic inequality.
-/

open Finset Real

namespace IsingLattice

noncomputable section

def partialSum (a : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range (i+1), a j

theorem partialSum_next (a : ℕ → ℝ) (i : ℕ) :
    partialSum a (i+1) = partialSum a i + a (i+1) := sum_range_succ _ _

theorem partialSum_square {a : ℕ → ℝ} {c : ℝ} (ha : ∀ i, 0 ≤ a i) (i : ℕ)
    (h : c ≤ a i * partialSum a i) : c ≤ partialSum a i ^ 2 := by
  have hi : a i ≤ partialSum a i :=
    single_le_sum (fun j _ => ha j) (mem_range.mpr (Nat.lt_succ_self i))
  exact h.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hi ((ha i).trans hi))

theorem log_step {x a c : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hc : 0 < c)
    (hs : c ≤ x^2) (hp : c ≤ a*(x+a)) :
    c * (Real.log (x+a) - Real.log x) ≤ 2*a^2 := by
  have hx' := add_pos_of_pos_of_nonneg hx ha
  have h0 := Real.log_le_sub_one_of_pos (div_pos hx' hx)
  rw [Real.log_div hx'.ne' hx.ne'] at h0
  have h1 : c * (a / (x+a)) ≤ a^2 := by
    rw [← mul_div_assoc, div_le_iff₀ hx']
    nlinarith [mul_le_mul_of_nonneg_right hp ha]
  have h2 : c * (a^2 / (x*(x+a))) ≤ a^2 := by
    have hcx : c ≤ x*(x+a) := by nlinarith
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hx hx')]
    exact (mul_le_mul_of_nonneg_right hcx (sq_nonneg _)).trans_eq (mul_comm _ _)
  have he : (x+a)/x - 1 = a/(x+a) + a^2/(x*(x+a)) := by
    field_simp
    ring
  rw [he] at h0
  apply (mul_le_mul_of_nonneg_left h0 hc.le).trans
  rw [mul_add, two_mul]
  exact add_le_add h1 h2

/-- The estimate holds simultaneously on every interval of dyadic scales.
The weight on a shell may be any upper bound for the squared axial value. -/
theorem axial_interval {a B : ℕ → ℝ} {c : ℝ} (ha : ∀ i, 0 ≤ a i) (hc : 0 < c)
    (hB : ∀ i, a (i+1)^2 ≤ B (i+1) - B i)
    (m k : ℕ) (hp : ∀ i ≤ m+k, c ≤ a i * partialSum a i) :
    c * Real.log (1 + c * k / partialSum a m ^ 2) ≤ 4 * (B (m+k) - B m) := by
  have hpos (i : ℕ) (hi : i ≤ m+k) : 0 < partialSum a i := by
    by_contra! h
    exact not_le_of_gt hc ((hp i hi).trans (mul_nonpos_of_nonneg_of_nonpos (ha _) h))
  have hboth (l : ℕ) (hl : l ≤ k) :
      partialSum a m ^ 2 + c * l ≤ partialSum a (m+l)^2 ∧
      c * (Real.log (partialSum a (m+l)) - Real.log (partialSum a m))
        ≤ 2 * (B (m+l) - B m) := by
    induction l with
    | zero => simp
    | succ l ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have h := hp (m+l+1) (by omega)
      rw [partialSum_next] at h
      have hp0 := hpos (m+l) (by omega)
      have hx := partialSum_square ha (m+l) (hp _ (by omega))
      have step := log_step hp0 (ha (m+l+1)) hc hx h
      rw [← partialSum_next] at step h
      constructor
      · rw [Nat.cast_succ, ← Nat.add_assoc, partialSum_next]
        rw [partialSum_next] at h
        nlinarith [mul_nonneg hp0.le (ha (m+l+1))]
      · rw [← Nat.add_assoc]
        linarith [hB (m+l)]
  obtain ⟨h1,h2⟩ := hboth k le_rfl
  have hm := hpos m (by omega)
  have hn := hpos (m+k) le_rfl
  have hr : 1 + c * k / partialSum a m ^ 2 ≤
      partialSum a (m+k)^2 / partialSum a m ^ 2 := by
    rw [← div_self (pow_pos hm 2).ne', ← add_div]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hlog := Real.log_le_log (by positivity) hr
  rw [Real.log_div (pow_pos hn 2).ne' (pow_pos hm 2).ne',
    Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  linarith [mul_le_mul_of_nonneg_left hlog hc.le]

/-- Equation (annularhardy) with m initial and k further shells. The only
scale restriction is the one on which (axialproduct) is supplied. -/
theorem annular_bubble (G : Site → ℝ) (h : AxialLower G)
    {c : ℝ} (hc : 0 < c) (m k : ℕ)
    (hp : ∀ i ≤ m+k, c ≤ axial G i * partialSum (axial G) i) :
    c * Real.log (1 + c * k / partialSum (axial G) m ^ 2) ≤
      4 * 8^4 * (bubble G (2 * 2^(m+k)) - bubble G (2 * 2^m)) := by
  have hs := axial_interval (B := fun j => 8^4 * coarseBubble G j)
    (axial_nonneg G h) hc (fun i => by rw [← mul_sub]; exact axial_shell G h i) m k hp
  rw [← mul_sub, ← mul_assoc] at hs
  exact hs

end
end IsingLattice
