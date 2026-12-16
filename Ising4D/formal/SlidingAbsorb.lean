import Ising4D.formal.SlidingRange

/-!
# Absorbing the large-scale error

All estimates use the actual ordinary susceptibility truncated at
positive integer radii. The large numerical constants merely fix
one choice of M and L satisfying the strict absorption inequality.
No attempt is made to optimize them.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

open PalmEstimate

variable {U c : ℝ} {n W : ℕ}

theorem spin_sum_mono (hβ : 0 ≤ β) : Monotone (spinSum β) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (box_mono h) fun _ _ _ => G_nonneg hβ _

theorem spin_split (hβ : 0 ≤ β) (hr : 0 < r) (hn : n ≤ r) :
    spinSum β r ≤ spinSum β n + (3*(r:ℝ))^4 * G β (axis n) := by
  let S := box r \ box n
  have hb : ∑ x ∈ S, G β x = spinSum β r - spinSum β n :=
    eq_sub_iff_add_eq.mpr (sum_sdiff (box_mono hn))
  have hu : ∑ x ∈ S, G β x ≤ ∑ _x ∈ S, G β (axis n) := by
    refine sum_le_sum fun x hx => (mms_upper hβ x).trans (G_axis_antitone hβ ?_)
    exact (lt_of_not_ge (mt maxRadius_le.mp (mem_sdiff.mp hx).2)).le
  have hc : (S.card:ℝ) ≤ (3*(r:ℝ))^4 := by
    have ht : S.card ≤ (box r).card := card_le_card sdiff_subset
    rw [box_card] at ht
    exact_mod_cast ht.trans (Nat.pow_le_pow_left (show 2*r+1 ≤ 3*r by omega) 4)
  rw [sum_const,nsmul_eq_mul,hb] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hc (G_nonneg hβ (axis n))]

theorem split_bound (hβ : 0 ≤ β) (hn : 0 < n) (hr : n ≤ r) (hi : r ≤ W*m)
    (hc : (n:ℝ)^2 ≤ c*(r:ℝ)^2) :
    normalizedSpin β r ≤ c*normalizedSpin β n +
      81*(W:ℝ)^2*((m:ℝ)^2*G β (axis n)) := by
  have hr' := hn.trans_le hr
  have hs : normalizedSpin β n * (n:ℝ)^2 = spinSum β n :=
    div_mul_cancel₀ _ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hc (spin_nonneg hβ n)
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg r)
    (show (r:ℝ) ≤ W*(m:ℝ) by exact_mod_cast hi) 2
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (sq_nonneg (r:ℝ)) (G_nonneg hβ (axis n)))
  rw [normalizedSpin,div_le_iff₀ (by positivity)]
  linarith only [spin_split hβ hr' hr,h₁,h₃,hs]

def localCost : ℝ :=
  (1+81^2*32^4) + (81*64^2)*(2*10000*81*33^3*1000000000000000000^3)

theorem localCost_pos : 0 < localCost := by unfold localCost; positivity

theorem short_multiple (hβ : 0 ≤ β) (hr : 0 < r) (hk : 0 < k) (hk' : k < 32) :
    normalizedSpin β (k*r) ≤ localCost*normalizedSpin β r := by
  have hs := split_bound (m := r) hβ hr (show r ≤ k*r from Nat.le_mul_of_pos_left _ hk)
    (Nat.mul_le_mul_right r hk'.le) (c := 1) (by
      rw [one_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hk)) 2)
  have hu : r ≤ maxRadius (axis r) := by
    have hv := (mem_box.mp (maxRadius_le.mp (le_refl (maxRadius (axis r))))) 0
    simp [axis] at hv
    omega
  have hp := spin_pointwise hβ hr hu
  have hn := spin_nonneg hβ r
  unfold localCost
  push_cast at hs
  linarith only [hs,hp,hn]

theorem long_multiple (hβ : 0 ≤ β) (hr : 0 < r) (hk : 32 ≤ k) (h : Upper β r U) :
    normalizedSpin β (k*r) ≤ localCost*normalizedSpin β r + U/2 := by
  let m := (k/32)*r
  have hm : 0 < k/32 := by omega
  have hp : 0 < m := Nat.mul_pos hm hr
  have hl : 32*m ≤ k*r := by
    unfold m
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le k 32)
  have hu : k*r ≤ 64*m := by
    unfold m
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₁ : 16*m ≤ k*r := by omega
  have hc : ((↑(16*m):ℝ))^2 ≤ (1/4)*(↑(k*r):ℝ)^2 := by
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (32*m))
      (show (↑(32*m):ℝ) ≤ ↑(k*r) by exact_mod_cast hl) 2
    push_cast at hs ⊢
    linarith only [hs]
  have hs := split_bound hβ (show 0 < 16*m by positivity) h₁ hu hc
  have ht : normalizedSpin β (16*m) ≤ U := by
    unfold m
    rw [← mul_assoc]
    exact h _
  have hx := axial_bound hβ hr hm (show 1 ≤ (10000:ℕ) by norm_num)
    (show 0 < (1000000000000000000:ℕ) by norm_num) h (show m = k/32*r from rfl)
  unfold rowBudget at hx
  unfold localCost
  push_cast at hs hx
  linarith only [ht,hx,hs,h.nonneg hβ,spin_nonneg hβ r]

theorem Upper.improve (h : Upper β r U) (hβ : 0 ≤ β) (hr : 0 < r) :
    Upper β r (localCost*normalizedSpin β r + U/2) := by
  intro k
  have hn := h.nonneg hβ
  rcases eq_zero_or_pos k with hk|hk
  · have hx := spin_nonneg hβ r
    have ht := localCost_pos
    simp only [hk,zero_mul,normalizedSpin,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,div_zero]
    exact add_nonneg (mul_nonneg ht.le hx) (by positivity)
  rcases lt_or_ge k 32 with hk'|hk'
  · exact (short_multiple hβ hr hk hk').trans (le_add_of_nonneg_right (by positivity))
  · exact long_multiple hβ hr hk' h

end
end IsingLattice.Sliding
