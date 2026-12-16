import Ising4D.formal.CutRatios

/-!
# Absorbing all numerical costs on separated windows

The constants for the two path tests are fixed before taking a tail
of temperatures. The small disconnection probability is retained
in the tolerance for errors before conditioning.
-/

namespace IsingLattice.FreeEndpoint
noncomputable section
open Filter Thermal IsingCurrent.Detector
open scoped Topology

variable {t X ε Q U L A : ℝ} {W : Windows}

structure WindowRatios (t : ℝ) (W : Windows) : Prop where
  positive : 1 ≤ W.n
  lower : T t ≤ (W.C.m:ℝ)
  near : (W.N₃:ℝ)^2 * T t^40 ≤ chi (betaC-t)
  first : CutRatios (T t) W.C
  second : CutRatios (T t) W.D

theorem WindowRatios.small (h : WindowRatios t W) :
    (W.N₁:ℝ)^2 * T t^40 ≤ chi (betaC-t) := by
  have h1 := W.first_late.le.trans (W.D.ml.le.trans ((through_cut W.D).trans W.n₃))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr h1 : (W.N₁:ℝ) ≤ W.N₃) 2) (by positivity)).trans h.near

theorem q_tolerance (hX : 1 ≤ X) (hU : 128*U ≤ X) (hQ : 0 ≤ Q)
    (hq : 1 ≤ U*X*Q) (hε : 1/X ≤ ε) :
    64 * (1/X^8) ≤ Q/2 * ε^2 := by
  have hp := zero_lt_one.trans_le hX
  have h1 : 128 ≤ X^2*Q := by
    linarith only [hq,mul_le_mul_of_nonneg_right hU (by positivity : 0 ≤ X*Q)]
  refine le_trans (b := Q/2 *(1/X)^2) ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hε 2) (by positivity))
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hX (by norm_num : (2:ℕ) ≤ 6)) hQ)
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg X)]

theorem eps_tolerance (hX : 32 ≤ X) (hε : 1/X ≤ ε) :
    10 * (1/X^8) ≤ ε/2 := by
  have h1 : 1 ≤ X := by linarith only [hX]
  have h2 : 20 ≤ X^7 := (show (20:ℝ)≤X by linarith only [hX]).trans
    (by simpa using pow_le_pow_right₀ h1 (by norm_num : (1:ℕ)≤7))
  refine le_trans (b := (1/X)/2) ?_ (div_le_div_of_nonneg_right hε (by norm_num))
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h1)]

theorem WindowRatios.path_le (h : WindowRatios t W) (hT : 1 ≤ T t) (hL : 0 ≤ L)
    (hl : 2*L ≤ T t) :
    pathCost L W ≤ 1/T t^8 := by
  rw [pathCost]
  have hp := zero_lt_one.trans_le hT
  refine (mul_le_mul_of_nonneg_left (add_le_add (h.first.path hT) (h.second.path hT))
    hL).trans ?_
  calc
    _ = 2*L * (1/T t^9) := by ring
    _ ≤ T t * (1/T t^9) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by field_simp; ring

theorem uniform_ready (h : SharpEnvelope betaC A 2 (Real.log 2)) :
    ∀ᶠ t in 𝓝[>] 0, ∀ n : ℕ, T t ≤ (n:ℝ) → CrossingReady (betaC-t) 2 n := by
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (eventually_crossingReady h)
  filter_upwards [eventual_logSize_lower ordered_nonempty,T_atTop.eventually_ge_atTop (n₀:ℝ)]
    with t ht h₀ n hT
  exact lower_ready (sub_nonneg.mpr ht.2.1.le) (sub_le_self _ ht.1.le)
    (hn _ (Nat.cast_le.mp (h₀.trans hT)))

theorem uniform_costs (h : SharpEnvelope betaC A 2 (Real.log 2)) (hL : 0 < L) :
    ∀ᶠ t in 𝓝[>] 0, ∀ W : Windows, WindowRatios t W → ∀ ε : ℝ, 1/T t ≤ ε →
      Costs (betaC-t) 2 actualIR ε (1/T t^36) (1/T t^8) W ∧
        pathCost L W ≤ 1/T t^8 := by
  let U := 48 * bubbleBudget actualIR
  filter_upwards [eventual_logSize_lower ordered_nonempty,uniform_ready h,
    coarse_upper Sliding.infrared,T_atTop.eventually_ge_atTop 32,
    T_atTop.eventually_ge_atTop (2*L),T_atTop.eventually_ge_atTop (128*U),
    T_atTop.eventually_ge_atTop (481*actualIR),
    T_atTop.eventually_ge_atTop (neutralFactor 2 actualIR)]
      with t ht hr hc h32 hl hu hi hn W hw ε hε
  have hT := ht.2.2.1
  have hp := zero_lt_one.trans_le hT
  have hb := (sub_pos.mpr ht.2.1).le
  have hs := summable_of_lt_betaC hb (sub_lt_self _ ht.1)
  have hχ := chi_pos hb hs
  have hq := q_pos hb hs
  have hq' : 1 ≤ U*T t*q (betaC-t) := by
    change 1 ≤ 48*bubbleBudget (PalmEstimate.pointCost Sliding.constant)*T t*q (betaC-t)
    linarith only [hc.2.2,mul_le_mul_of_nonneg_right hc.2.1 hq.le]
  have h1 := q_tolerance hT hu hq.le hq' hε
  have h2 := eps_tolerance h32 hε
  have h3 : 1/T t^36 ≤ 1/T t^8 := div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ hT (by norm_num : (8:ℕ) ≤ 36))
  have hr' := hw.lower.trans (Nat.cast_le.mpr (W.C.ml.le.trans W.separated))
  have hnear := unread_small actualIR_nonneg (hw.positive.trans W.n₁) hT hi hχ hw.small
  have hfar := unread_small actualIR_nonneg (hw.positive.trans W.late) hT hi hχ hw.near
  have hC := hw.first.cross hT hn
  have hD := hw.second.cross hT hn
  refine ⟨⟨hw.first.ready h32 hr hw.lower,hw.second.ready h32 hr hr',
    lt_of_lt_of_le (by positivity) hε,by positivity,?_,hnear,hfar,?_,?_⟩,hw.path_le hT hL.le hl⟩
  · linarith only [h1,h3]
  · linarith only [h2,h3,hD.1]
  · rw [defectRate]
    linarith only [h1,hC.1,hC.2,hD.2,show 0 ≤ 1/T t^8 by positivity]

end
end IsingLattice.FreeEndpoint
