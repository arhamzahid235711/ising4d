import Ising4D.formal.EarlyDominance

/-!
# Two different caps for the singular endpoint test

For an upper bound on μ(F) use the relative comparison at a high
cap. This retains the small additive error and pays q⁻¹ only on
the tail. For a lower bound compare the complement at a low cap.
The only tail now charged is under the unrestricted product law.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Endpoint Thermal
open scoped Topology

def tailBudget (I : ℝ) := 3 * (powerBudget I)^2

theorem tailBudget_nonneg (I : ℝ) : 0 ≤ tailBudget I := by
  unfold tailBudget
  positivity

variable {β I ε K L t : ℝ}

theorem clip_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (hL : 0 < L) (v : Site) :
    0 ≤ clip β L v :=
  div_nonneg (le_min (singular_nonneg hβ hs v) hL.le) hL.le

theorem unrestricted_tail (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hL : 0 < L) :
    0 ≤ unrestrictedEndpoint β (singular β) - L * unrestrictedEndpoint β (clip β L) ∧
    unrestrictedEndpoint β (singular β) - L * unrestrictedEndpoint β (clip β L) ≤
      tailBudget I / L ^ ((3:ℝ)/4) := by
  have h := avg_tail hβ hs hL (majorant_nonneg (G_nonneg hβ)) (fun _ _ _ _ => le_rfl)
  exact ⟨h.1,h.2.trans (div_le_div_of_nonneg_right (singular_power_avg hβ hs hir) (by positivity))⟩

theorem conditioned_tail (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hL : 0 < L) :
    0 ≤ conditionedEndpoint β (singular β) - L * conditionedEndpoint β (clip β L) ∧
    conditionedEndpoint β (singular β) - L * conditionedEndpoint β (clip β L) ≤
      tailBudget I / L ^ ((3:ℝ)/4) / q β := by
  have h := avg_tail hβ hs hL (J_nonneg hβ) (J_majorant hβ le_rfl)
  have hq := q_pos hβ hs
  rw [conditionedEndpoint,conditionedEndpoint,←mul_div_assoc,←sub_div]
  exact ⟨div_nonneg h.1 hq.le,div_le_div_of_nonneg_right
    (h.2.trans (div_le_div_of_nonneg_right (singular_power_avg hβ hs hir) (by positivity))) hq.le⟩

theorem unrestricted_singular (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I) :
    unrestrictedEndpoint β (singular β) ≤ 1 + tailBudget I := by
  have h := (unrestricted_tail hβ hs hir zero_lt_one).2
  rw [one_mul,Real.one_rpow,div_one] at h
  have h1 := unrestricted_unit hβ hs (clip_nonneg hβ hs zero_lt_one)
    (fun v => (le_abs_self _).trans (clip_bound hβ hs zero_lt_one v))
  linarith only [h,h1]

theorem EarlyComparison.singular_upper (h : EarlyComparison β ε) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (hir : InfraredMajorant β I) (hε : 0 ≤ ε) (hL : 0 < L) :
    conditionedEndpoint β (singular β) - unrestrictedEndpoint β (singular β) ≤
      ε/2*(1+tailBudget I) + (L * (ε^2/16) + tailBudget I / L^((3:ℝ)/4) / q β) := by
  have hi := h _ (clip_nonneg hβ hs hL)
    (fun v => (le_abs_self _).trans (clip_bound hβ hs hL v))
  have hl := (unrestricted_tail hβ hs hir hL).1
  have hu := (conditioned_tail hβ hs hir hL).2
  have he := unrestricted_singular hβ hs hir
  linarith only [hl,hu,mul_le_mul_of_nonneg_left hi hL.le,
    mul_nonneg hε hl,mul_le_mul_of_nonneg_left he hε]

theorem EarlyComparison.singular_lower (h : EarlyComparison β ε) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (hir : InfraredMajorant β I) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hL : 0 < L) :
    unrestrictedEndpoint β (singular β) - conditionedEndpoint β (singular β) ≤
      L * ε + tailBudget I / L^((3:ℝ)/4) := by
  have hi := h.unit_gap hβ hs hε hε' (clip_nonneg hβ hs hL)
    (fun v => (le_abs_self _).trans (clip_bound hβ hs hL v))
  have hl := (unrestricted_tail hβ hs hir hL).2
  have hu := (conditioned_tail hβ hs hir hL).1
  linarith only [hl,hu,mul_le_mul_of_nonneg_left (abs_le.mp hi).1 hL.le]

theorem small_cap (ht : 1 ≤ T t) (hK : 0 ≤ K) (hk : ε ≤ K * T t ^ (-(99:ℝ)/100)) (I : ℝ) :
    T t ^ ((1:ℝ)/2) * ε + tailBudget I / (T t ^ ((1:ℝ)/2)) ^ ((3:ℝ)/4) ≤
      (K + tailBudget I) * T t ^ (-((1:ℝ)/4)) := by
  have hp := zero_lt_one.trans_le ht
  rw [add_mul,← Real.rpow_mul hp.le,div_eq_mul_inv (tailBudget I),←Real.rpow_neg hp.le]
  refine add_le_add ((mul_le_mul_of_nonneg_left hk (by positivity)).trans ?_)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by norm_num))
      (tailBudget_nonneg I))
  rw [mul_left_comm,←Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)) hK

theorem large_cap {U : ℝ} (ht : 1 ≤ T t) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hk : ε ≤ K * T t ^ (-(99:ℝ)/100)) (I : ℝ)
    (hq : 0 < q β) (hu : 1 ≤ U * T t * q β) :
    ε/2*(1+tailBudget I) +
      (ceiling t * (ε^2/16) + tailBudget I / (ceiling t)^((3:ℝ)/4) / q β) ≤
      (K*(1+tailBudget I) + (K^2 + tailBudget I*U)) * T t ^ (-((1:ℝ)/4)) := by
  have hp := zero_lt_one.trans_le ht
  have hi := tailBudget_nonneg I
  have hl : 0 < ceiling t := Real.rpow_pos_of_pos hp _
  have he : ε/2 ≤ K * T t ^ (-((1:ℝ)/4)) := (half_le_self hε).trans
    (hk.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)) hK))
  have he2 : ε^2/16 ≤ K^2 * T t ^ (-(23:ℝ)/12) := by
    have h := pow_le_pow_left₀ hε hk 2
    rw [mul_pow,←Real.rpow_mul_natCast hp.le] at h
    exact (show ε^2/16 ≤ ε^2 by linarith only [sq_nonneg ε]).trans
      (h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by norm_num))
        (sq_nonneg K)))
  rw [add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right he (by positivity)).trans_eq
    (mul_right_comm _ _ _)) ((add_le_add (mul_le_mul_of_nonneg_left he2 hl.le) le_rfl).trans
      (clip_rate_bound hp hi hq hu))

theorem EarlyEstimate.slope (h : EarlyEstimate K) (hK : 0 ≤ K)
    (hir : InfraredMajorant betaC I) :
    Rate (fun t => bubbleSlope (betaC-t) - productSlope (betaC-t)) 0 (1/4) := by
  let U := 48 * bubbleBudget I
  let P := K * (1+tailBudget I) + (K^2 + tailBudget I * U)
  let N := K + tailBudget I
  have hi := tailBudget_nonneg I
  have hb := coarse_budget hir
  have hu : 0 ≤ U := by positivity
  have hp : 0 ≤ P := by positivity
  have hn : 0 ≤ N := by positivity
  refine ⟨2 * (P+N),by positivity,?_⟩
  filter_upwards [h,eventual_logSize_lower ordered_nonempty,coarse_upper hir] with t he ht hv
  obtain ⟨ε,hε,hε',hk,hc⟩ := he
  have hβ := (sub_pos.mpr ht.2.1).le
  have hs := summable_of_lt_betaC hβ (sub_lt_self _ ht.1)
  have hq := q_pos hβ hs
  have hq' : 1 ≤ U * T t * q (betaC-t) := by
    unfold U
    linarith only [hv.2.2,mul_le_mul_of_nonneg_right hv.2.1 hq.le]
  have hT := zero_lt_one.trans_le ht.2.2.1
  have hIR := hir.lower hβ (sub_le_self _ ht.1.le)
  have h1 := (hc.singular_upper hβ hs hIR hε.le
    (show 0 < ceiling t from Real.rpow_pos_of_pos hT _)).trans
    (large_cap ht.2.2.1 hK hε.le hk I hq hq')
  have h2 := (hc.singular_lower hβ hs hIR hε.le hε'
    (Real.rpow_pos_of_pos hT ((1:ℝ)/2))).trans (small_cap ht.2.2.1 hK hk I)
  rw [sub_zero,bubbleSlope,productSlope,←mul_sub,abs_mul,abs_of_pos
    (by norm_num : (0:ℝ)<2),mul_assoc]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (by norm_num)
  · exact neg_le.mp ((neg_sub _ _).le.trans (h2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp) (by positivity))))
  · exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hn) (by positivity))

end
end IsingLattice.Spectral
