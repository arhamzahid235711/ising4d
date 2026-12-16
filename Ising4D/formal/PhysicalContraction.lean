import Ising4D.formal.PhysicalSequence

/-!
# A quantitative contraction for Bg, including incomplete intervals

On the positive branch, U ≥ 1/6. The exact fourth-power mesh gives
a contraction of at least 2/i per complete step. An incomplete step
does not need any lower bound on the bubble increment.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Real IsingFlow
open scoped Topology

variable {C K s : ℝ} {i : ℕ}

def deviation (t : ℝ) := |U t - 1/3|

theorem Ready.contract_inside (h : Ready C i) (hs : s ∈ Set.Icc (sample (i+1)) (sample i)) :
    3*inc (sample i) s * U (sample i) ≤ 1 :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (inc_bounds h.lvl h.next hs.1 hs.2).2 (by norm_num : (0:ℝ) ≤ 3)) h.nonneg).trans h.contract

theorem Ready.dev_inside (h : Ready C i) (hC : 0 ≤ C)
    (hs : s ∈ Set.Icc (sample (i+1)) (sample i)) :
    deviation s ≤ deviation (sample i) - 3*inc (sample i) s * U (sample i) *
      deviation (sample i) + allowance C * tick i ^ 2 := by
  have hq := h.quartic hC hs
  have he : U s - 1/3 =
      (1-3*inc (sample i) s*U (sample i)) * (U (sample i) - 1/3) +
      (U s - U (sample i) - inc (sample i) s * U (sample i) * (1-3*U (sample i))) := by ring
  unfold deviation
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ hq)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (h.contract_inside hs)),sub_mul,one_mul]

theorem Ready.dev_next (h : Ready C i) (hC : 0 ≤ C) (hu : 1/6 ≤ U (sample i)) :
    deviation (sample (i+1)) ≤
      (1-2*tick i)*deviation (sample i) + allowance C * tick i ^ 2 := by
  refine (h.dev_inside hC h.next_mem).trans ?_
  refine add_le_add ?_ le_rfl
  have hm : 2*tick i ≤ 3*change i * U (sample i) := by
    linarith only [h.bounds.1,mul_le_mul_of_nonneg_left hu h.pos.le]
  rw [sub_mul,one_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hm (abs_nonneg _)) _

theorem dev_induction (h : Ready C i) (hC : 0 ≤ C) (hu : 1/6 ≤ U (sample i))
    (hK : allowance C ≤ K) (hd : deviation (sample i) ≤ K*tick i) :
    deviation (sample (i+1)) ≤ K*tick (i+1) := by
  have hk := (allowance_pos hC).le.trans hK
  have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1-2*tick i by linarith only [h.small])
  refine (h.dev_next hC hu).trans ?_
  linarith only [hh,mul_le_mul_of_nonneg_left (tick_drop h.index).2 hk,
    mul_le_mul_of_nonneg_right hK (sq_nonneg (tick i))]

theorem dev_rate (hC : 0 ≤ C) (hr : ∀ᶠ i in atTop, Ready C i) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, deviation (sample i) ≤ K*tick i := by
  have hu := (sample_convergence hC hr).1.eventually_const_le (show (1:ℝ)/6 < 1/3 by norm_num)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hr.and hu)
  let K := max (allowance C) (deviation (sample n) / tick n)
  have hK : allowance C ≤ K := le_max_left _ _
  refine ⟨K,(allowance_pos hC).trans_le hK,eventually_atTop.mpr ⟨n,?_⟩⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => exact (div_le_iff₀ (tick_pos (hn n le_rfl).1.index)).mp (le_max_right _ _)
  | succ i hi ih => exact dev_induction (hn i hi).1 hC (hn i hi).2 hK ih

theorem dev_interpolate (h : Ready C i) (hC : 0 ≤ C)
    (hd : deviation (sample i) ≤ K*tick i) (hs : s ∈ Set.Icc (sample (i+1)) (sample i)) :
    deviation s ≤ (K+allowance C)*tick i := by
  have h₁ : 0 ≤ 3*inc (sample i) s * U (sample i) * deviation (sample i) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (h.size hs).1) h.nonneg) (abs_nonneg _)
  have h₂ : tick i ^ 2 ≤ tick i := by
    nlinarith only [h.small,tick_pos h.index]
  linarith only [h.dev_inside hC hs,h₁,hd,mul_le_mul_of_nonneg_left h₂ (allowance_pos hC).le]

end
end IsingLattice.Thermal.Physical
