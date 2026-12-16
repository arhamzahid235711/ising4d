import Ising4D.formal.PhysicalWindow

/-!
# Plug the actual sampled Ising observables into the two-flow theorem

The only comparisons required for the first conclusion are at
successive samples. The error sequence in the pivotal premise is
identically zero because no critical local observable replaces either
physical response.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Real Finset IsingFlow
open scoped Topology

variable {C b s : ℝ} {i N : ℕ}

def allowance (C : ℝ) := 226*(C+48)

theorem allowance_pos (hc : 0 ≤ C) : 0 < allowance C := by unfold allowance; positivity

theorem Ready.thermal (h : Ready C i) (hc : 0 ≤ C)
    (hs : s ∈ Set.Icc (sample (i+1)) (sample i)) :
    |V s / V (sample i) - 1 + inc (sample i) s * U (sample i)| ≤
      allowance C * tick i^2 := by
  obtain ⟨hd,hu⟩ := h.size hs
  refine ((h.comp _ hs).thermal_defect h.Bpos).trans ?_
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left (budget_le h.lvl hd hu) hc,sq_nonneg (tick i)]

theorem Ready.quartic (h : Ready C i) (hc : 0 ≤ C)
    (hs : s ∈ Set.Icc (sample (i+1)) (sample i)) :
    |U s - U (sample i) - inc (sample i) s * U (sample i) * (1-3*U (sample i))| ≤
      allowance C * tick i^2 := by
  obtain ⟨hd,hu⟩ := h.size hs
  have hp := h.Bpos.trans_le (B_anti (h.next.1.trans_le hs.1) hs.2
    (h.lvl.2.1.trans (half_le_self critical_point_bounds.1.le)))
  refine ((h.comp _ hs).quartic_defect h.Bpos hp h.nonneg h.bound).trans ?_
  unfold allowance
  exact (mul_le_mul_of_nonneg_left (budget_le h.lvl hd hu)
    (by positivity : 0 ≤ C+48)).trans_eq (by ring)

theorem unsummable (h : ∀ i ≥ N, Ready C i) :
    ¬ Summable (fun i => change (i+N)) := by
  intro hs
  let x := fun i => B (sample (i+N))
  have hx (i) : 0 < x i := (h _ (by omega : N ≤ i+N)).Bpos
  have ht : Tendsto x atTop atTop :=
    (PalmEstimate.bubble_atTop.comp sample_limit).comp (tendsto_add_atTop_nat N)
  obtain ⟨m,hm⟩ := ((tendsto_log_atTop.comp ht).eventually_gt_atTop
    ((∑' i, change (i+N)) + log (x 0))).exists
  have hl : log (x m) - log (x 0) ≤ ∑' i, change (i+N) := by
    rw [← sum_range_sub (fun i => log (x i)) m]
    apply le_trans _ (hs.sum_le_tsum (range m) (fun i _ => (h _ (by omega : N ≤ i+N)).pos.le))
    apply sum_le_sum
    intro i _
    rw [← log_div (hx _).ne' (hx _).ne']
    apply (log_le_sub_one_of_pos (div_pos (hx _) (hx _))).trans_eq
    unfold x change inc
    rw [Nat.add_right_comm i 1 N]
  exact not_le_of_gt hm (sub_le_iff_le_add.mp hl)

theorem sample_convergence (hC : 0 ≤ C) (hr : ∀ᶠ i in atTop, Ready C i) :
    Tendsto (fun i => U (sample i)) atTop (𝓝 (1/3)) ∧
    ∃ Q : ℝ, 0 < Q ∧ Tendsto (fun i => bubbleQ (sample i)) atTop (𝓝 Q) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  let u := fun i => U (sample (i+N))
  let v := fun i => V (sample (i+N))
  let x := fun i => B (sample (i+N))
  let d := fun i => change (i+N)
  have h (i) := hN (i+N) (by omega)
  have hs := tick_square N (hN N le_rfl).index
  have hd : Summable (fun i => d i ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hs.mul_left 225)
    intro i
    exact (pow_le_pow_left₀ (h i).pos.le (h i).bounds.2 2).trans_eq (by ring)
  have hq : Summable (defect u d) := by
    apply Summable.of_norm_bounded _ (hs.mul_left (allowance C))
    intro i
    rw [Real.norm_eq_abs,defect]
    unfold u
    rw [Nat.add_right_comm i 1 N]
    exact (h i).quartic hC (h i).next_mem
  have ht : Summable (fun i => v (i+1)/v i - 1 + d i * u i) := by
    apply Summable.of_norm_bounded _ (hs.mul_left (allowance C))
    intro i
    rw [Real.norm_eq_abs]
    unfold v
    rw [Nat.add_right_comm i 1 N]
    exact (h i).thermal hC (h i).next_mem
  obtain ⟨hu,Q,hQ,hl⟩ := positive_amplitude u v x d (fun _ => 0) 4
    (fun i => (h i).nonneg) (fun i => (h i).bound) (fun i => (h i).pos.le)
    (fun i => (h i).contract) (fun i => (h i).Vpos) (fun i => (h i).Bpos)
    (fun i => by unfold x d change inc; rw [Nat.add_right_comm i 1 N])
    hd hq ht (unsummable hN) pivotConstant pivotConstant_pos tendsto_const_nhds
    (Eventually.of_forall fun i => by rw [add_zero]; exact (h i).pivot)
  exact ⟨(tendsto_add_atTop_iff_nat N).mp hu,Q,hQ,(tendsto_add_atTop_iff_nat N).mp hl⟩

end
end IsingLattice.Thermal.Physical
