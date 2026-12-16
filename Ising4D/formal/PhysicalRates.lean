import Ising4D.formal.PhysicalLog

/-!
# Interpolation and a positive amplitude with error O(B⁻¹ᐟ⁴)

Convergence on the mesh leaves a tail of logarithmic errors. Sum
with the exact telescoping majorant 2(1/i-1/(i+1)). Both the final
partial step and exponentiation are accounted for before passing to
all sufficiently small positive temperatures.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Real
open scoped Topology

variable {C K Q t : ℝ} {i : ℕ}

theorem log_tail {f : ℕ → ℝ} {a : ℝ} (hK : 0 < K) (hi : 1 ≤ i)
    (hf : Tendsto f atTop (𝓝 a))
    (he : ∀ j ≥ i, |f (j+1)-f j| ≤ K * tick j^2) :
    |a - f i| ≤ 2*K*tick i := by
  have hh (j) (hj : i ≤ j) : |f j-f i| ≤ 2*K*(tick i-tick j) := by
    induction j,hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      apply (abs_sub_le _ (f j) _).trans
      linarith only [he j hj,ih,mul_le_mul_of_nonneg_left (tick_drop (hi.trans hj)).1 hK.le]
  apply le_of_tendsto ((hf.sub_const (f i)).abs)
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (hh j hj).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (tick_pos (hi.trans hj)).le) (by positivity))

theorem Ready.tick_le (h : Ready C i) (ht : t ∈ Set.Icc (sample (i+1)) (sample i)) :
    tick i ≤ 2*(B t)^(-(1:ℝ)/4) := by
  have hB := (h.positive_inside ht).1
  have hu := B_anti h.next.1 ht.1
    ((ht.2.trans h.lvl.2.1).trans (half_le_self critical_point_bounds.1.le))
  rw [h.next.2.2] at hu
  have hv := rpow_le_rpow_of_nonpos hB hu (by norm_num : -(1:ℝ)/4 ≤ 0)
  rw [← rpow_natCast_mul (Nat.cast_nonneg _),
    show (↑(4:ℕ):ℝ)*(-(1:ℝ)/4) = -1 by norm_num,rpow_neg_one] at hv
  have hh : (1:ℝ) ≤ i := by exact_mod_cast h.index
  apply le_trans _ (mul_le_mul_of_nonneg_left hv zero_le_two)
  have hp := zero_lt_one.trans_le hh
  rw [tick,Nat.cast_succ,← one_div,← div_eq_mul_inv,div_le_div_iff₀ hp (by positivity)]
  linarith

/-- The two errors are estimated on every point of each interval.
In the possibly shortened final step only one endpoint uses the mesh. -/
theorem log_rates (hC : 0 ≤ C) (hr : ∀ᶠ i in atTop, Ready C i) :
    ∃ Q K L : ℝ, 0 < Q ∧ 0 < K ∧ 0 < L ∧ ∀ᶠ t in 𝓝[>] 0,
      0 < bubbleQ t ∧ deviation t ≤ K * (B t)^(-(1:ℝ)/4) ∧
      |log (bubbleQ t)-log Q| ≤ L * (B t)^(-(1:ℝ)/4) := by
  obtain ⟨_,Q,hQ,hq⟩ := sample_convergence hC hr
  obtain ⟨K,hK,hk⟩ := uniform_errors hC hr
  let L := logCost C K
  have hL : 0 < L := logCost_pos hC hK
  have ha := allowance_pos hC
  refine ⟨Q,2*(K+allowance C),6*L,hQ,by positivity,by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hk
  filter_upwards [between_samples N] with t ht
  obtain ⟨i,hi,hlo,hhi⟩ := ht
  obtain ⟨h,hu⟩ := hN i hi
  have h₀ : t ∈ Set.Icc (sample (i+1)) (sample i) := ⟨hlo,hhi⟩
  have htick := h.tick_le h₀
  have hlog : |log Q-log (bubbleQ (sample i))| ≤ 2*L*tick i :=
    log_tail (f := fun j => log (bubbleQ (sample j))) hL h.index (hq.log hQ.ne')
      (fun j hj => ((hN j (hi.trans hj)).2 _ (hN j (hi.trans hj)).1.next_mem).2)
  have hdrop : tick i ^ 2 ≤ tick i := by nlinarith only [h.small,tick_pos h.index]
  obtain ⟨hu',he⟩ := hu t h₀
  refine ⟨(h.positive_inside h₀).2.2,hu'.trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left htick (by positivity : 0 ≤ K+allowance C)).trans_eq
      (by ring)
  apply (abs_sub_le _ (log (bubbleQ (sample i))) _).trans
  rw [abs_sub_comm (log (bubbleQ (sample i))) (log Q)]
  change |log (bubbleQ t) - log (bubbleQ (sample i))| ≤ L * tick i ^ 2 at he
  linarith only [he,hlog,mul_le_mul_of_nonneg_left hdrop hL.le,
    mul_le_mul_of_nonneg_left htick hL.le]

theorem rates (hb : 0 < b) (h : Tendsto bubbleRatio (𝓝[>] 0) (𝓝 b))
    (hc : Comparisons) :
    ∃ Q K L : ℝ, 0 < Q ∧ 0 < K ∧ 0 < L ∧ ∀ᶠ t in 𝓝[>] 0,
      |B t*g (betaC-t)-1/3| ≤ K * (B t)^(-(1:ℝ)/4) ∧
      |bubbleQ t-Q| ≤ L * (B t)^(-(1:ℝ)/4) := by
  obtain ⟨C,hC,hr⟩ := ready hb h hc
  obtain ⟨Q,K,L,hQ,hK,hL,he⟩ := log_rates hC hr
  have ht : Tendsto (fun t => L * (B t)^(-(1:ℝ)/4)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_div,mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
        PalmEstimate.bubble_atTop).const_mul L
  refine ⟨Q,K,Q*(2*L),hQ,hK,by positivity,?_⟩
  filter_upwards [he,ht.eventually_le_const zero_lt_one] with t he ht
  have hh : bubbleQ t-Q = Q * (exp (log (bubbleQ t)-log Q)-1) := by
    rw [exp_sub,exp_log he.1,exp_log hQ,mul_sub,mul_div_cancel₀ _ hQ.ne',mul_one]
  refine ⟨he.2.1,?_⟩
  rw [hh,abs_mul,abs_of_pos hQ,mul_assoc,mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_exp_sub_one_le (he.2.2.trans ht)).trans
    (mul_le_mul_of_nonneg_left he.2.2 zero_le_two)) hQ.le

end
end IsingLattice.Thermal.Physical
