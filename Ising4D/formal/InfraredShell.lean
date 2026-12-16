import Ising4D.formal.LatticeCollar

/-!
# Cardinality of a shell and spin mass of a box

These are finite sums in the maximum norm. The infrared assumption
is on the full free spin limit.
-/

namespace IsingLattice
noncomputable section
open Finset

variable {β C : ℝ}

/-- Cardinal bound for the entire unit shell of the maximum norm. -/
theorem box_shell_card (r : ℕ) :
    ((box (r+1) \ box r).card : ℝ) ≤ 80 * ((r : ℝ)+1)^3 := by
  have h : box r ⊆ box (r+1) := box_mono (Nat.le_succ _)
  rw [card_sdiff h,Nat.cast_sub (card_le_card h),box_card,box_card]
  push_cast
  nlinarith [show 0 ≤ (r : ℝ) by positivity, sq_nonneg (r : ℝ), pow_nonneg (Nat.cast_nonneg (α:=ℝ) r) 3]

theorem infrared_shell (hβ : 0 ≤ β) (hIR : InfraredMajorant β C) (r : ℕ) :
    (∑ v ∈ box (r+1) \ box r, G β v) ≤ 80 * C * ((r : ℝ)+1) := by
  have hC : 0 ≤ C := (mul_nonneg (G_nonneg hβ 0) (sq_nonneg _)).trans (hIR 0)
  have hd : 0 < ((r : ℝ)+1)^2 := by positivity
  have h (v : Site) (hv : v ∈ box (r+1) \ box r) :
      G β v ≤ C / ((r : ℝ)+1)^2 := by
    have hv' : r+1 ≤ maxRadius v :=
      Nat.succ_le_of_lt (lt_of_not_ge (mt maxRadius_le.mp (mem_sdiff.mp hv).2))
    have hu : (r : ℝ)+1 ≤ 1 + (maxRadius v : ℝ) := by
      exact_mod_cast (show r+1 ≤ 1+maxRadius v by omega)
    exact (le_div_iff₀ hd).mpr ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu 2) (G_nonneg hβ v)).trans (hIR v))
  calc
    _ ≤ ∑ _v ∈ box (r+1) \ box r, C / ((r : ℝ)+1)^2 := sum_le_sum h
    _ = ((box (r+1) \ box r).card : ℝ) * (C / ((r : ℝ)+1)^2) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ (80 * ((r : ℝ)+1)^3) * (C / ((r : ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_right (box_shell_card r) (div_nonneg hC hd.le)
    _ = _ := by field_simp; ring

/-- Summed version of the homogeneous two-point majorant in dimension four. -/
theorem infrared_box (hβ : 0 ≤ β) (hIR : InfraredMajorant β C) (R : ℕ) :
    (∑ v ∈ box R, G β v) ≤ C * (1+40*(R : ℝ)*((R : ℝ)+1)) := by
  induction R with
  | zero =>
    have he : box 0 = {0} := by
      obtain ⟨x,hx⟩ := card_eq_one.mp (show (box 0).card = 1 by simp [box_card])
      have h : (0 : Site) = x := mem_singleton.mp (hx ▸ zero_mem_box 0)
      rw [h]
      exact hx
    simpa [he] using hIR 0
  | succ r ih =>
    rw [← sum_sdiff (box_mono (Nat.le_succ r))]
    apply (add_le_add (infrared_shell hβ hIR r) ih).trans_eq
    push_cast
    ring

end
end IsingLattice
