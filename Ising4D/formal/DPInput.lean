import Ising4D.formal.SharpLength
import Ising4D.formal.InfraredShell

/-!
# From the published axial inequality to the sharp envelope

Here (1.13) of Duminil-Copin and Panis is an input, in dimension four,
including its truncated susceptibility and its factor of β. We use
only the range where no sharp set exists at radius 4n. This suffices
even if the first admissible radius is taken as a real infimum.
-/

namespace IsingLattice
noncomputable section
open Finset Real Filter
open scoped Topology

variable {A b β : ℝ} {n₀ n k : ℕ}

/-- Radial upper comparison from the MMS inequalities. -/
def AxialUpper (H : Site → ℝ) : Prop := ∀ x, H x ≤ H (axis (maxRadius x))
def NearUpper : Prop := ∀ β ∈ Set.Icc (betaC/2) betaC, AxialUpper (G β)

def spinSum (β : ℝ) (R : ℕ) : ℝ := ∑ x ∈ box R, G β x

/-- The truncation is in the maximum norm. The k=0 term in the second
sum has coefficient two, even when the two marked sites coincide. -/
def dpDen (β : ℝ) (n : ℕ) :=
  spinSum β (4*n) + (n:ℝ)^2 *
    ∑ k ∈ range (4*n+1), ((k:ℝ)+2) * G β (axis k)

def DP13 (n₀ : ℕ) (b : ℝ) : Prop :=
  ∀ β ∈ Set.Icc (betaC/2) betaC, ∀ n : ℕ, n₀ ≤ n →
    ¬ AtSharpScale β (4*n) → b ≤ β * G β (axis n) * dpDen β n

theorem AtSharpScale.mono (h : AtSharpScale β n) (hn : n ≤ k) :
    AtSharpScale β k := by
  obtain ⟨S,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨S,h₁.trans hn,h₂,fun u hu v hv => (h₃ u hu v hv).trans (by omega),h₄⟩

theorem spinSum_zero (hβ : 0 ≤ β) : spinSum β 0 = 1 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (box 0).card = 1 by simp [box_card])
  have h : (0 : Site) = x := mem_singleton.mp (hx ▸ zero_mem_box 0)
  rw [spinSum,hx, sum_singleton,← h,G_zero hβ]

theorem spinSum_next (hβ : 0 ≤ β) (hu : AxialUpper (G β)) (r : ℕ) :
    spinSum β (r+1) ≤ spinSum β r + 80*((r:ℝ)+1)^3 * G β (axis (r+1)) := by
  rw [spinSum,spinSum,← sum_sdiff (box_mono (Nat.le_succ _)),add_comm]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _x ∈ box (r+1) \ box r, G β (axis (r+1)) := by
      apply sum_le_sum
      intro x hx
      have h₁ := maxRadius_le.mpr (mem_sdiff.mp hx).1
      have h₂ := mt maxRadius_le.mp (mem_sdiff.mp hx).2
      have h : maxRadius x = r+1 := by omega
      simpa only [h] using hu x
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_shell_card r) (G_nonneg hβ _)

theorem spinSum_prefix (hβ : 0 ≤ β) (hu : AxialUpper (G β)) (r : ℕ)
    {C : ℝ} (hr : 80 * (r:ℝ)^2 ≤ C) (hC : 1 ≤ C) :
    spinSum β r ≤ C * axialPrefix (G β) (r+1) := by
  induction r with
  | zero => simpa [axialPrefix,spinSum_zero hβ] using hC
  | succ r ih =>
    push_cast at hr
    have hr' : 80 * (r:ℝ)^2 ≤ C := by nlinarith [show (0:ℝ) ≤ r by positivity]
    apply (spinSum_next hβ hu r).trans
    rw [axialPrefix,sum_range_succ,←add_assoc, mul_add C (1 + _)]
    apply add_le_add (ih hr')
    rw [Nat.cast_succ]
    exact le_trans (le_of_eq (show 80 * ((r:ℝ)+1)^3 * G β (axis (r+1)) =
      80 * ((r:ℝ)+1)^2 * (((r:ℝ)+1) * G β (axis (r+1))) by ring))
      (mul_le_mul_of_nonneg_right hr (mul_nonneg (by positivity) (G_nonneg hβ _)))

theorem dpDen_upper (hβ : 0 ≤ β) (hu : AxialUpper (G β)) (hn : 1 ≤ n) :
    dpDen β n ≤ 1283 * (n:ℝ)^2 * axialPrefix (G β) (4*n+1) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := spinSum_prefix hβ hu (4*n) (C := 1280*(n:ℝ)^2)
    (by push_cast; exact le_of_eq (by ring)) (by nlinarith)
  have h₂ : ∑ k ∈ range (4*n+1), ((k:ℝ)+2) * G β (axis k) ≤
      3 * axialPrefix (G β) (4*n+1) := by
    rw [axialPrefix,sum_range_succ',sum_range_succ']
    simp only [Nat.cast_zero, zero_add, zero_mul, axis_zero, G_zero hβ, mul_one, add_zero]
    rw [mul_add,mul_one, mul_sum,add_comm]
    apply add_le_add (by norm_num)
    apply sum_le_sum
    intro k _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (G_nonneg hβ _)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [dpDen]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (n:ℝ))]

theorem DP13.axial (h₀ : 1 ≤ n₀) (hu : NearUpper) (hd : DP13 n₀ b) :
    SharpAxial n₀ (b / (1283*betaC)) := by
  intro β hβ B hB n hn hnB
  have hpos := critical_point_bounds.1
  have hv := (half_pos hpos).le.trans hβ.1
  have hp := hd β hβ n hn (fun h => hB (h.mono (by omega)))
  have hq := dpDen_upper hv (hu β hβ) (h₀.trans hn)
  have hs : 0 ≤ axialPrefix (G β) (4*n+1) :=
    add_nonneg zero_le_one (sum_nonneg fun k _ => mul_nonneg (by positivity) (G_nonneg hv _))
  have hg := G_nonneg hv (axis n)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 1283*betaC)]
  apply hp.trans
  exact (mul_le_mul_of_nonneg_left hq (mul_nonneg hv hg)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ.2 hg)
      (by positivity)).trans_eq (by ring))

end
end IsingLattice
