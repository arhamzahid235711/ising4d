import Ising4D.formal.CoarseSpin
import Ising4D.formal.PalmSlide

/-!
# Spin normalisation of an actual annular mark set

The field separate from the spin assumptions is one numerical test
on the discarded central radius. At the prescribed choice r = R/J
it costs a constant times log(2+R) / J^2.
-/

namespace IsingLattice

noncomputable section

open Finset Real PalmEstimate
open scoped Classical

def bandMass (γ : ℝ) (r R : ℕ) : ℝ := spinSum γ R - spinSum γ r

structure SpinWindow (γ C c : ℝ) (r R : ℕ) : Prop where
  nonneg : 0 ≤ γ
  positive : 0 < c
  radius : 1 ≤ R
  order : r ≤ R
  infrared : InfraredMajorant γ C
  coarse : CoarseSpin γ c R
  discard : 82 * C * (1+(r:ℝ))^2 * log (2+(R:ℝ)) ≤ c * (1+(R:ℝ))^2

variable {γ C c T : ℝ} {r R : ℕ}

theorem SpinWindow.center (u : SpinWindow γ C c r R) :
    2 * spinSum γ r ≤ spinSum γ R := by
  have hl := log_pos (show (1:ℝ) < 2+R by linarith [Nat.cast_nonneg (α := ℝ) R])
  have hC := zero_le_one.trans (u.infrared.one_le u.nonneg)
  have hr := infrared_box u.nonneg u.infrared r
  have he : 1+40*(r:ℝ)*(r+1) ≤ 41 * (1+(r:ℝ))^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hx := hr.trans (mul_le_mul_of_nonneg_left he hC)
  have hs := u.discard.trans (u.coarse.sum_lower u.nonneg u.positive.le)
  apply le_of_mul_le_mul_right _ hl
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_right _ hl.le
  unfold spinSum
  linarith only [hx]

theorem SpinWindow.retained (u : SpinWindow γ C c r R) :
    spinSum γ R ≤ 2 * bandMass γ r R := by
  unfold bandMass
  linarith only [u.center]

theorem SpinWindow.lower (u : SpinWindow γ C c r R) :
    c * (1+(R:ℝ))^2 ≤ 2 * bandMass γ r R * log (2+(R:ℝ)) := by
  have hl := log_pos (show (1:ℝ) < 2+R by linarith [Nat.cast_nonneg (α := ℝ) R])
  exact (u.coarse.sum_lower u.nonneg u.positive.le).trans
    (mul_le_mul_of_nonneg_right u.retained hl.le)

theorem SpinWindow.mass_pos (u : SpinWindow γ C c r R) : 0 < bandMass γ r R := by
  have hl := log_pos (show (1:ℝ) < 2+R by linarith [Nat.cast_nonneg (α := ℝ) R])
  have hc := u.positive
  have hh := lt_of_lt_of_le (by positivity : 0 < c * (1+(R:ℝ))^2) u.lower
  by_contra! h
  exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) hl.le) hh

/-- Each shifted chain sum fits inside the spin mass of the larger
box. The proof gives the same estimate at every fixed dilation. -/
theorem SpinWindow.slide (u : SpinWindow γ C c r R) (hs : SlidingIR γ T)
    (hT : 0 ≤ T) (n : ℕ) (hn : 1 ≤ n) :
    spinSum γ (n*R) ≤ 2 * (n:ℝ)^2 * T * bandMass γ r R := by
  have hR : 0 < (R:ℝ) := by exact_mod_cast u.radius
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := hs u.radius (show R ≤ n*R by simpa using Nat.mul_le_mul_right R hn)
  rw [normalizedSpin,normalizedSpin,Nat.cast_mul,mul_pow,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)] at ht
  apply le_of_mul_le_mul_right _ (show 0 < (R:ℝ)^2 by positivity)
  have hu := mul_le_mul_of_nonneg_left u.retained
    (show 0 ≤ T * ((n:ℝ)^2 * (R:ℝ)^2) by positivity)
  linarith only [ht,hu]

theorem SpinWindow.slide_four (u : SpinWindow γ C c r R) (hs : SlidingIR γ T)
    (hT : 0 ≤ T) : spinSum γ (4*R) ≤ 32 * T * bandMass γ r R := by
  have hh := u.slide hs hT 4 (by decide)
  norm_num at hh
  exact hh

/-- Total weight |D|/s of a constant marker. Using the whole box in
the cardinality bound absorbs lattice rounding. -/
theorem SpinWindow.weight_le (u : SpinWindow γ C c r R) :
    ((box R).card:ℝ) * (bandMass γ r R)⁻¹ ≤
      32 / c * (1+(R:ℝ))^2 * log (2+(R:ℝ)) := by
  have hc := u.positive
  have hs := u.mass_pos
  have hx : ((box R).card:ℝ) ≤ (2*(1+(R:ℝ)))^4 := by
    rw [box_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hu := mul_le_mul_of_nonneg_right u.lower (sq_nonneg (1+(R:ℝ)))
  have hh := mul_le_mul_of_nonneg_right hx hc.le
  rw [← div_eq_mul_inv,div_le_iff₀ hs]
  field_simp
  rw [le_div_iff₀ hc]
  linarith only [hu,hh]


/-- The central discard test holds at logarithmic width J. Taking
r = floor(R_real/J), R = floor(R_real) gives rJ ≤ 1+R. -/
theorem SpinWindow.of_width (hγ : 0 ≤ γ) (hc : 0 < c) (hR : 1 ≤ R) (hr : r ≤ R)
    (hIR : InfraredMajorant γ C) (hG : CoarseSpin γ c R)
    {J : ℝ} (hJ : log (2+(R:ℝ)) ≤ J) (hJ' : 328*C ≤ c*J)
    (hsmall : (r:ℝ)*J ≤ 1+R) (hlarge : J ≤ 1+R) :
    SpinWindow γ C c r R := by
  refine ⟨hγ,hc,hR,hr,hIR,hG,?_⟩
  have hj := lt_of_lt_of_le
    (log_pos (show (1:ℝ) < 2+R by linarith [Nat.cast_nonneg (α := ℝ) R])) hJ
  have hC := zero_lt_one.trans_le (hIR.one_le hγ)
  have h₁ : (1+(r:ℝ))*J ≤ 2*(1+R) := by linarith only [hsmall,hlarge]
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ := mul_le_mul_of_nonneg_right hJ' (sq_nonneg (1+(R:ℝ)))
  apply le_trans (mul_le_mul_of_nonneg_left hJ
    (show 0 ≤ 82*C*(1+(r:ℝ))^2 by positivity))
  apply le_of_mul_le_mul_right _ hj
  linarith only [mul_le_mul_of_nonneg_left h₂ hC.le,h₃]

end
end IsingLattice
