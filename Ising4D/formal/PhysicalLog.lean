import Ising4D.formal.PhysicalContraction

/-!
# Absolute control of the logarithmic amplitude

The scaled logarithm changes by the relative bubble increment times
the signed deviation of Bg, with a summable quadratic error. We
estimate it on the entire sample interval, using both comparisons.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Real IsingFlow
open scoped Topology

variable {C K s : ℝ} {i : ℕ}

theorem Ready.positive_inside (h : Ready C i)
    (hs : s ∈ Set.Icc (sample (i+1)) (sample i)) :
    0 < B s ∧ 0 < V s ∧ 0 < bubbleQ s := by
  have hβ := (hs.2.trans h.lvl.2.1).trans (half_le_self critical_point_bounds.1.le)
  have ht := h.next.1.trans_le hs.1
  have hp := h.Bpos.trans_le (B_anti ht hs.2
    (h.lvl.2.1.trans (half_le_self critical_point_bounds.1.le)))
  have hv := q_pos (sub_nonneg.mpr hβ)
    (summable_of_lt_betaC (sub_nonneg.mpr hβ) (sub_lt_self _ ht))
  exact ⟨hp,hv,mul_pos hv (rpow_pos_of_pos hp _)⟩

theorem log_scaled {t : ℝ} (hp : 0 < B t) (hv : 0 < V t) :
    log (bubbleQ t) = log (V t) + log (B t) / 3 := by
  change log (V t * B t ^ ((1:ℝ)/3)) = _
  rw [log_mul hv.ne' (rpow_pos_of_pos hp _).ne',log_rpow hp]
  ring

def logCost (C K : ℝ) := 15000 + 5*allowance C + 15*K

theorem logCost_pos (hc : 0 ≤ C) (hk : 0 < K) : 0 < logCost C K := by
  have := allowance_pos hc
  unfold logCost
  positivity

theorem Ready.log_inside (h : Ready C i) (hc : 0 ≤ C)
    (ha : allowance C*tick i^2 ≤ 1/6) (hdev : deviation (sample i) ≤ K*tick i)
    (hs : s ∈ Set.Icc (sample (i+1)) (sample i)) :
    |log (bubbleQ s) - log (bubbleQ (sample i))| ≤ logCost C K * tick i ^ 2 := by
  obtain ⟨hb,hv,-⟩ := h.positive_inside hs
  let d := inc (sample i) s
  have hd : 0 ≤ d := (h.size hs).1
  have hu : d ≤ 15*tick i := (h.size hs).2
  have he := h.thermal hc hs
  have hq := log_increment_bound (V s / V (sample i)) (-(d*U (sample i)))
    (by change -(1/3) ≤ -(inc (sample i) s * U (sample i)); linarith only [h.contract_inside hs])
    (by rw [sub_neg_eq_add]; exact he.trans ha)
  rw [sub_neg_eq_add,sub_neg_eq_add,neg_sq,log_div hv.ne' h.Vpos.ne'] at hq
  have hl := log_error (B s/B (sample i))
    (by unfold d inc at hd; linarith only [hd])
  rw [log_div hb.ne' h.Bpos.ne'] at hl
  have h₁ : |log (V s) - log (V (sample i)) + d*U (sample i)| ≤
      (14400 + 5*allowance C)*tick i^2 := by
    have hx : d*U (sample i) ≤ 60*tick i := by
      linarith only [hu,mul_le_mul_of_nonneg_left h.bound hd]
    apply hq.trans
    unfold d at *
    linarith only [he,pow_le_pow_left₀ (mul_nonneg hd h.nonneg) hx 2]
  have h₂ : |log (B s) - log (B (sample i)) - d| ≤ 450*tick i^2 := by
    apply hl.trans
    change 2*d^2 ≤ 450*tick i^2
    linarith only [pow_le_pow_left₀ hd hu 2]
  have h₃ : |d*(U (sample i)-1/3)| ≤ 15*K*tick i^2 := by
    rw [abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul hu hdev (abs_nonneg _) (hd.trans hu)).trans_eq (by ring)
  rw [log_scaled hb hv,log_scaled h.Bpos h.Vpos]
  unfold logCost
  obtain ⟨h₁l,h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l,h₂u⟩ := abs_le.mp h₂
  obtain ⟨h₃l,h₃u⟩ := abs_le.mp h₃
  rw [abs_le]
  constructor <;> linarith only [h₁l,h₁u,h₂l,h₂u,h₃l,h₃u,sq_nonneg (tick i)]

theorem uniform_errors (hc : 0 ≤ C) (hr : ∀ᶠ i in atTop, Ready C i) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, Ready C i ∧
      ∀ s ∈ Set.Icc (sample (i+1)) (sample i),
        deviation s ≤ (K+allowance C)*tick i ∧
        |log (bubbleQ s) - log (bubbleQ (sample i))| ≤ logCost C K * tick i ^ 2 := by
  obtain ⟨K,hK,hx⟩ := dev_rate hc hr
  have ht : Tendsto (fun i => allowance C * tick i^2) atTop (𝓝 0) := by
    simpa using (tick_top.pow 2).const_mul (allowance C)
  refine ⟨K,hK,?_⟩
  filter_upwards [hr,hx,ht.eventually_le_const (show (0:ℝ) < 1/6 by norm_num)] with i h hd ha
  exact ⟨h,fun s hs => ⟨dev_interpolate h hc hd hs,h.log_inside hc ha hd hs⟩⟩

end
end IsingLattice.Thermal.Physical
