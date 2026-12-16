import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boxes, axial scales and a shell of the four-dimensional spin bubble

Sites are integer vectors. Radii here are integers, as after rounding in the
manuscript. The only spin assumption used by the shell bound is its explicit
pointwise comparison on one positive block.
-/

open Finset

namespace IsingLattice

abbrev Site := Fin 4 → ℤ

def axis (r : ℕ) : Site := fun i => if i = 0 then r else 0

def l1 (x : Site) : ℕ := ∑ i, (x i).natAbs

def box (r : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Fin 4 => Icc (-(r : ℤ)) (r : ℤ)

theorem mem_box {r : ℕ} {x : Site} :
    x ∈ box r ↔ ∀ i, -(r : ℤ) ≤ x i ∧ x i ≤ (r : ℤ) := by
  simp [box, Fintype.mem_piFinset]

theorem box_mono {r s : ℕ} (h : r ≤ s) : box r ⊆ box s := by
  intro x hx
  refine mem_box.mpr fun i => ?_
  have hi := mem_box.mp hx i
  omega

@[simp] theorem zero_mem_box (r : ℕ) : (0 : Site) ∈ box r := by
  simp [mem_box]

theorem self_mem_box (x : Site) : x ∈ box (l1 x) := by
  apply mem_box.mpr
  intro i
  have hi : (x i).natAbs ≤ l1 x :=
    single_le_sum (f := fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

theorem l1_le_of_mem_box {x : Site} {r : ℕ} (hx : x ∈ box r) :
    l1 x ≤ 4 * r := by
  calc
    _ ≤ ∑ _i : Fin 4, r := sum_le_sum fun i _ => by
      have hi := mem_box.mp hx i
      omega
    _ = _ := by simp

def block (r : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Fin 4 => Ioc (r : ℤ) ((2 * r : ℕ) : ℤ)

theorem card_block (r : ℕ) : (block r).card = r^4 := by
  rw [block, Fintype.card_piFinset_const, Int.card_Ioc]
  congr 1
  omega

theorem block_shell (r : ℕ) : block r ⊆ box (2*r) \ box r := by
  intro x hx
  have hi := fun i => mem_Ioc.mp (Fintype.mem_piFinset.mp hx i)
  refine mem_sdiff.mpr ⟨mem_box.mpr (fun i => ?_), fun h => ?_⟩
  · have := hi i
    omega
  · exact not_le_of_gt (hi 0).1 (mem_box.mp h 0).2

noncomputable section

def bubble (G : Site → ℝ) (r : ℕ) : ℝ := ∑ x ∈ box r, G x ^ 2

theorem bubble_mono (G : Site → ℝ) : Monotone (bubble G) := by
  intro r s h
  exact sum_le_sum_of_subset_of_nonneg (box_mono h) fun i _ _ => sq_nonneg _

theorem bubble_one (G : Site → ℝ) (h : G 0 = 1) (r : ℕ) : 1 ≤ bubble G r := by
  simpa [h] using single_le_sum (s := box r) (f := fun x => G x ^ 2)
    (fun _ _ => sq_nonneg _) (zero_mem_box r)

/-- A sufficient form of the MMS comparison, combining the lower axial
bound at l¹ distance with monotonicity along that axis. -/
def AxialLower (G : Site → ℝ) : Prop :=
  ∀ x r, l1 x ≤ r → 0 ≤ G (axis r) ∧ G (axis r) ≤ G x

theorem block_bubble (G : Site → ℝ) (h : AxialLower G) (r : ℕ) :
    (r : ℝ)^4 * G (axis (8*r))^2 ≤ bubble G (2*r) - bubble G r := by
  have hs : box r ⊆ box (2*r) := box_mono (by omega)
  have hsum : ∑ x ∈ box (2*r) \ box r, G x ^ 2 = bubble G (2*r) - bubble G r :=
    eq_sub_iff_add_eq.mpr (sum_sdiff hs)
  calc
    _ = ∑ _ ∈ block r, G (axis (8*r))^2 := by
      rw [sum_const, card_block, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ ∑ x ∈ block r, G x ^ 2 := by
      apply sum_le_sum
      intro x hx
      have hl := l1_le_of_mem_box (mem_sdiff.mp (block_shell r hx)).1
      obtain ⟨h0,hu⟩ := h x (8*r) (by omega)
      exact pow_le_pow_left₀ h0 hu 2
    _ ≤ ∑ x ∈ box (2*r) \ box r, G x ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (block_shell r) fun _ _ _ => sq_nonneg _
    _ = _ := hsum

def scale (i : ℕ) : ℕ := 8 * 2^i

def axial (G : Site → ℝ) (i : ℕ) : ℝ :=
  (scale i : ℝ)^2 * G (axis (scale i))

def coarseBubble (G : Site → ℝ) (i : ℕ) : ℝ := bubble G (2 * 2^i)

theorem axial_nonneg (G : Site → ℝ) (h : AxialLower G) (i : ℕ) : 0 ≤ axial G i := by
  have h0 := (h 0 (scale i) (by simp [l1])).1
  exact mul_nonneg (sq_nonneg _) h0

theorem axial_shell (G : Site → ℝ) (h : AxialLower G) (i : ℕ) :
    axial G (i+1)^2 ≤ 8^4 * (coarseBubble G (i+1) - coarseBubble G i) := by
  have hi := block_bubble G h (2^(i+1))
  rw [show (2:ℕ)^(i+1) = 2 * 2^i by rw [pow_succ, mul_comm]] at hi
  unfold axial scale coarseBubble
  rw [show (2:ℕ)^(i+1) = 2 * 2^i by rw [pow_succ, mul_comm]]
  rw [Nat.cast_mul (8 : ℕ), Nat.cast_ofNat]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 8^4))
  exact le_of_eq (by ring)

end
end IsingLattice
