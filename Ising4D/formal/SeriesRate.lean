import Ising4D.formal.GapProduct
import Ising4D.formal.SpinProfile

/-!
# A polynomial loss for a common annulus accuracy

Suppose the row errors, both projection gaps, every insertion charge
and the geometric remainder cost at most d. For two series of fewer
than U bands all resulting errors together cost at most 121 U^4 d.
The bound holds before any normalization of depleted masses.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real
open scoped Classical

variable {S : Finset Site} {o : Site} {m M m' : ℕ}
variable {β γ B C β' B' C' θ η ε d U R : ℝ}

/-- Common accuracy for the scalar inputs after choosing the volume. -/
structure SeriesRate (w : AnnularSeries S o m M β γ B C) (θ ε d U : ℝ) : Prop where
  row : 0 ≤ θ
  row_small : θ ≤ 1
  row_bound : θ ≤ d
  charge : 0 ≤ ε
  charge_bound : ε ≤ d
  count : (w.k:ℝ)+1 ≤ U
  inner : gapError B C m w.l ≤ d
  outer : gapError B C w.r M ≤ d
  residual : exp (-(w.k:ℝ)*w.α) ≤ d

variable {w : AnnularSeries S o m M β γ B C} {v : AnnularSeries S o m' M β' γ B' C'}

theorem SeriesRate.count_le (s : SeriesRate w θ ε d U) : (w.k:ℝ) ≤ U :=
  (le_add_of_nonneg_right zero_le_one).trans s.count

theorem SeriesRate.one_le (s : SeriesRate w θ ε d U) : 1 ≤ U :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans s.count

theorem SeriesRate.d_nonneg (s : SeriesRate w θ ε d U) : 0 ≤ d := s.row.trans s.row_bound

theorem SeriesRate.drift_le (s : SeriesRate w θ ε d U) (i : ℕ) (hi : i ≤ w.k) :
    w.drift θ ε i ≤ 5 * U^2 * d := by
  have hθ := s.row
  have hd := s.d_nonneg
  have hU := zero_le_one.trans s.one_le
  have hi' : (i:ℝ) ≤ U := (Nat.cast_le.mpr hi).trans s.count_le
  have hf : θ * (1+θ) ≤ d * 2 :=
    mul_le_mul s.row_bound (by linarith only [s.row_small]) (by positivity) hd
  have hv : ε + (θ * (1+θ) + θ) ≤ 4*d := by
    linarith only [s.charge_bound,s.row_bound,hf]
  have he := mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg (i:ℝ)) w.rate)
  have hia : (i:ℝ)^2*w.α ≤ U^2 :=
    (mul_le_of_le_one_right (sq_nonneg _) w.rate_le).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hi' _)
  have hu := he.trans (mul_le_mul_of_nonneg_right hia (by positivity))
  have h₁ := mul_le_mul_of_nonneg_right (one_le_pow₀ s.one_le (n := 2)) hd
  unfold AnnularSeries.drift
  linarith only [hu,s.row_bound,h₁]

theorem SeriesRate.expansion_le (s : SeriesRate w θ ε d U) :
    w.expansionPrice θ ε ε ≤ 11 * U^2 * d := by
  have hθ := s.row
  have hd := s.d_nonneg
  have hU := zero_le_one.trans s.one_le
  have hs := add_le_add s.outer s.inner
  have hf := add_nonneg w.cuts.outer.error_nonneg w.cuts.inner.error_nonneg
  have hg := mul_le_mul (mul_le_mul s.count hs hf hU)
    (show 1+θ ≤ 2 by linarith only [s.row_small]) (by positivity) (by positivity)
  have hk := (mul_le_of_le_one_left (Nat.cast_nonneg w.k) w.rate_le).trans s.count_le
  have hc := mul_le_mul hk s.charge_bound s.charge hU
  have h₁ := mul_le_mul_of_nonneg_right (one_le_pow₀ s.one_le (n := 2)) hd
  have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ s.one_le (by decide : 2 ≠ 0)) hd
  unfold AnnularSeries.expansionPrice AnnularSeries.residualPrice
  linarith only [s.residual,s.drift_le w.k le_rfl,hg,hc,h₁,h₂]

theorem SeriesRate.exterior_le (s : SeriesRate w θ ε d U) :
    w.exteriorPrice θ ε ε ≤ 21 * U^3 * d := by
  have hθ := s.row
  have hd := s.d_nonneg
  have hU := zero_le_one.trans s.one_le
  have hs : (∑ i ∈ range w.k, w.drift θ ε i * (1+θ)) ≤
      (w.k:ℝ) * (5 * U^2 * d * 2) := by
    rw [← card_range w.k,← nsmul_eq_mul,← sum_const,card_range]
    exact sum_le_sum fun i hi => mul_le_mul
      (s.drift_le i (mem_range.mp hi).le) (by linarith only [s.row_small])
      (by positivity) (by positivity)
  have he := mul_le_mul_of_nonneg_left hs w.rate
  rw [← mul_assoc w.α] at he
  have hk := (mul_le_of_le_one_left (Nat.cast_nonneg w.k) w.rate_le).trans s.count_le
  have hu := he.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  have hv := mul_le_mul_of_nonneg_left s.one_le (show 0 ≤ U^2*d by positivity)
  unfold AnnularSeries.exteriorPrice
  linarith only [s.expansion_le,hu,hv]

theorem SeriesRate.gap_le (s : SeriesRate w θ ε d U) (t : SeriesRate v θ ε d U)
    (a : S) (ha : w.shortCharge a ≤ 2*U) (hR : 0 ≤ R) (hR' : R ≤ 2) :
    w.gapPrice a θ ε ε θ ε ε (v.exteriorPrice θ ε ε) (v.exteriorPrice θ ε ε) R ≤
      121 * U^4 * d := by
  have hd := s.d_nonneg
  have hU := zero_le_one.trans s.one_le
  have hw : 0 ≤ w.shortCharge a := by
    apply mul_nonneg w.rate
    exact sum_nonneg fun i hi => sum_nonneg fun z hz =>
      mul_nonneg (w.positive i (mem_range.mp hi) z hz) (G_nonneg w.strength _)
  have hθ := (mul_le_mul_of_nonneg_left s.row_bound hw).trans
    (mul_le_mul_of_nonneg_right ha hd)
  have hgap := (mul_le_mul_of_nonneg_left (add_le_add t.exterior_le t.exterior_le) hw).trans
    (mul_le_mul_of_nonneg_right ha (by positivity))
  have h₁ := mul_le_mul_of_nonneg_right (le_self_pow₀ s.one_le (by decide : 2 ≠ 0)) hd
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ s.one_le (by decide : 2 ≤ 4)) hd
  have hin : w.innerPrice a θ ε ε ≤ 13 * U^2 * d := by
    unfold AnnularSeries.innerPrice
    linarith only [s.expansion_le,hθ,h₁]
  have hr := (mul_le_mul_of_nonneg_left hin hR).trans
    (mul_le_mul_of_nonneg_right hR' (by positivity))
  unfold AnnularSeries.gapPrice
  linarith only [s.expansion_le,hgap,hr,h₂]

end
end IsingLattice
