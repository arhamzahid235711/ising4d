import Ising4D.formal.SlidingConvex

/-!
# From the long secant to an axial estimate at each multiple

M is a fixed large integer. A second, larger integer L controls the
tail of the transverse sum. Both are independent of temperature.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

open PalmEstimate Spectral

variable {L M : ℕ} {U : ℝ} {x y : Site}

theorem H_point (hβ : 0 ≤ β) (hm : m = k*r) (M : ℕ)
    (hx : x ∈ slice 0 m) (hy : y ∈ slice 0 m) :
    G β (axis (16*m)) - G β (axis (4*M*m)) ≤
      shifted β r k (y-x) - shifted β r (2*M*k) (y-x) := by
  obtain ⟨hu,ht⟩ := mem_filter.mp (slice_diff hx hy)
  rw [shifted,shifted,show 2*k*r = 2*m by rw [hm]; ring,
      show 2*(2*M*k)*r = 4*M*m by rw [hm]; ring]
  refine sub_le_sub ?_ (by_axis hβ _ 0 _ (by simp [ht,axis]))
  refine (mms_lower hβ _ _ ?_).2
  refine (l1_le_of_mem_box (r := 4*m) ?_).trans (by omega)
  refine mem_box.mpr fun i => ?_
  have hv := mem_box.mp hu i
  simp only [Pi.sub_apply] at hv
  by_cases hi : i = 0
  · simp [hi,axis,ht]; omega
  · simp [axis,hi]; omega

theorem H_long (hβ : 0 ≤ β) (hm : m = k*r) (M : ℕ) :
    ((slice 0 m).card:ℝ)^2*(G β (axis (16*m))-G β (axis (4*M*m))) ≤
      H β r m k - H β r m (2*M*k) := by
  have hu := sum_le_sum (s := slice 0 m) (fun x hx =>
    sum_le_sum (s := slice 0 m) (fun y hy => H_point hβ hm M hx hy))
  simp only [sum_const,nsmul_eq_mul,sum_sub_distrib] at hu
  rw [sq,mul_assoc]
  exact hu

theorem H_compare (hβ : 0 ≤ β) (hr : 0 < r) (hk : 0 < k) (hM : 1 ≤ M) (hL : 0 < L)
    (h : Upper β r U) (hm : m = k*r) :
    (m:ℝ)^2*(G β (axis (16*m)) - G β (axis (4*M*m))) ≤
      2*M*rowBudget β U r L := by
  let c := ((slice 0 m).card:ℝ)
  let d := G β (axis (16*m)) - G β (axis (4*M*m))
  let b := rowBudget β U r L
  have hp : 0 < m := by rw [hm]; positivity
  have hc : (m:ℝ)^3 ≤ c := by
    unfold c
    rw [slice_card]
    exact_mod_cast Nat.pow_le_pow_left (show m ≤ 2*m+1 by omega) 3
  have hc' := (show 0 < (m:ℝ)^3 by positivity).trans_le hc
  have hn : k ≤ 2*M*k := Nat.le_mul_of_pos_left _ (by omega)
  have ht := (H_long hβ hm M).trans ((secant hβ r m hk hn).trans
    (mul_le_mul_of_nonneg_left (H_near hβ hr hL h m) (Nat.cast_nonneg _)))
  change c^2*d ≤ (↑(2*M*k):ℝ)*(c*(r*b)) at ht
  change (m:ℝ)^2*d ≤ 2*M*b
  have hb : 0 ≤ b := rowBudget_nonneg hβ h _
  rcases le_total d 0 with hd|hd
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hd).trans (by positivity)
  have hu : c*d ≤ 2*M*b*m := by
    apply (mul_le_mul_left hc').mp
    rw [hm]
    push_cast at ht ⊢
    linarith only [ht]
  apply (mul_le_mul_right (show 0 < (m:ℝ) by positivity)).mp
  linarith only [hu,mul_le_mul_of_nonneg_right hc hd]

theorem axial_bound (hβ : 0 ≤ β) (hr : 0 < r) (hk : 0 < k) (hM : 1 ≤ M) (hL : 0 < L)
    (h : Upper β r U) (hm : m = k*r) :
    (m:ℝ)^2*G β (axis (16*m)) ≤ 2*M*rowBudget β U r L + U/(M:ℝ)^2 := by
  have hp : 0 < M*m := by rw [hm]; positivity
  have he := axis_average hβ hp
  have ht : normalizedSpin β (M*m) ≤ U := by rw [hm,← mul_assoc]; exact h _
  have hu := he.trans ht
  rw [← mul_assoc] at hu
  push_cast at hu
  have hf : (m:ℝ)^2*G β (axis (4*M*m)) ≤ U/(M:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hu]
  linarith only [H_compare hβ hr hk hM hL h hm,hf]

end
end IsingLattice.Sliding
