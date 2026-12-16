import Ising4D.formal.NarrowQ
import Ising4D.formal.PriceMatching

/-!
# Freezing a short enlargement of the disconnection test

Measure the radii at the warmer temperature. Both local masses match
at the colder temperature, uniformly down to arbitrarily small
positive deficits. This controls their difference without estimating
a new annular price at the colder temperature.
-/

namespace IsingLattice.Narrow

noncomputable section

open Filter Real Thermal PalmEstimate Temperature
open scoped Topology

variable {a b : ℝ}

theorem q_absorb :
    ∀ᶠ t in 𝓝[>] 0, 1/(T t)^3 ≤ relative t * q (betaC-t) := by
  filter_upwards [CutoffRange.eventually,coarse_upper Sliding.infrared,
    T_atTop.eventually_ge_atTop (48*bubbleBudget irCost),width_top.eventually_ge_atTop 1]
    with t ht h hT hw
  have hq := q_nonneg ht.subcritical.1
  have hp := ht.pos
  have hb : B t ≤ 3*bubbleBudget irCost*T t := h.2.1
  have h₁ : 16*B t ≤ (T t)^2 := by
    linarith only [hb,mul_le_mul_of_nonneg_right hT hp.le]
  rw [relative,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp,one_mul]
  have h₂ := h.2.2.trans (mul_le_mul_of_nonneg_right h₁ hq)
  have h₄ := le_mul_of_one_le_left hq hw
  linarith only [mul_le_mul_of_nonneg_right h₂ hp.le,mul_le_mul_of_nonneg_right h₄
    (pow_nonneg hp.le 3)]

theorem local_q_shift (ha : 0 < a) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
      ∀ d : ℕ, radius a t ≤ d → d ≤ radius b t → ∀ e : Site, l1 e = 1 →
      (1-relative t)*q (betaC-t) ≤ qR (betaC-s) e d ∧
      qR (betaC-s) e d ≤ (1+K*relative t)*q (betaC-t) := by
  obtain ⟨K,hK,h⟩ := narrow_q ha
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [h,q_absorb,CutoffRange.eventually,
    q_matching hb (Nat.cast_nonneg (α:=ℝ) 3)] with t ht hq hc hm s hs hst d hd hd' e he
  have hu := hm s hs hst d hd' e he.le
  rw [rpow_natCast] at hu
  have hh := abs_le.mp (hu.trans hq)
  obtain ⟨h₁,h₂⟩ := ht d hd e he
  rw [← relative_eq hc.pos] at h₂
  constructor <;> linarith only [hh.1,hh.2,h₁,h₂]

theorem q_short (ha : 0 < a) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
      ∀ d D : ℕ, radius a t ≤ d → d ≤ D → D ≤ radius b t →
      ∀ e : Site, l1 e = 1 →
        0 ≤ qR (betaC-s) e d - qR (betaC-s) e D ∧
        qR (betaC-s) e d - qR (betaC-s) e D ≤ K*T t^(-(99:ℝ)/100)*q (betaC-t) := by
  obtain ⟨K,hK,h⟩ := local_q_shift ha hb
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [h,CutoffRange.eventually] with t ht hc s hs hst d D hd hdD hD e he
  obtain ⟨hγ,hG,_,_⟩ := pair_parameters hc hs hst
  refine ⟨sub_nonneg.mpr (qR_antitone hγ hG e hdD),?_⟩
  rw [← relative_eq hc.pos]
  linarith only [(ht s hs hst d hd (hdD.trans hD) e he).2,
    (ht s hs hst D (hd.trans hdD) hD e he).1]

theorem q_upper_shift :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
      q (betaC-s) ≤ (1+K*T t^(-(99:ℝ)/100))*q (betaC-t) := by
  obtain ⟨K,hK,h⟩ := local_q_shift zero_lt_one zero_lt_one
  refine ⟨K,hK,?_⟩
  filter_upwards [h,CutoffRange.eventually] with t ht hc s hs hst
  obtain ⟨hγ,hG,_,_⟩ := pair_parameters hc hs hst
  rw [← relative_eq hc.pos]
  have he : l1 (IsingLattice.step 0) = 1 := (l1_one _).mpr ⟨0,Or.inl rfl⟩
  exact (qR_ge hγ hG _ he _).trans (ht s hs hst _ le_rfl le_rfl _ he).2

end
end IsingLattice.Narrow
