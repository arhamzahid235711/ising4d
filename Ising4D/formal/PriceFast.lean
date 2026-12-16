import Ising4D.formal.PriceScale
import Ising4D.formal.PinWindowFamily

/-!
# Rapid errors at the two windows

The inverse-power threshold for a pin also controls the denominator
of the squared remote hit cost. The comparison and path estimates at
shifted windows remain valid for this smaller clock.
-/

namespace IsingLattice.Narrow
noncomputable section

open Filter Real Thermal Grid PalmEstimate
open scoped Topology

variable {a b t : ℝ} {f : ℝ → ℝ}

def rootFactor := Charges.rootCost (betaC/2)

theorem rootFactor_pos : 0 < rootFactor :=
  (root_bound (half_pos critical_point_bounds.1) le_rfl).pos

def markThreshold (t : ℝ) := 4 * rootFactor * (1/T t^80)

theorem markThreshold_pos (ht : 0 < T t) : 0 < markThreshold t := by
  have := rootFactor_pos
  unfold markThreshold
  positivity

def pinFee (b t : ℝ) := logPrice (radius (b+40) t) (radius (b+30) t)

def markFee (b t : ℝ) := firstBound 2 irCost (pinFee b t) (radius (b+55) t) (radius (b+52) t)
  (smallRadius 2 t) (smallRadius 1 t) (radius (b+15) t)

def pairFee (b t : ℝ) := priceError 2 irCost (pinFee b t) (radius (b+55) t) (radius (b+52) t)
  (smallRadius 2 t) (smallRadius 1 t) (radius (b+15) t)

def remoteHit (b t : ℝ) := hitLoss 2 irCost (markThreshold t)
  (smallRadius 2 t) (radius (b+15) t)

theorem Rapid.pinFee (hb : 0 < b) : Rapid (Narrow.pinFee b) :=
  Rapid.mesh (by linarith : 0 < b+30) (by linarith : b+30 < b+40)

theorem Rapid.markFee (hb : 0 < b) : Rapid (Narrow.markFee b) := by
  have he := Rapid.pinFee hb
  have hg := Rapid.gap (by linarith : 0 < b+52) (by linarith : b+52 < b+55)
  have hm := (Rapid.gap zero_lt_one (by norm_num : (1:ℝ)<2)).micro
  have hx := (Poly.const zero_le_two).mul_rapid (Rapid.exchange
    (by linarith : 0 < b+15) (by linarith : b+15 < b+52) (by linarith : b+52 < b+55))
  exact ((he.add he).add (hg.add hm)).add (hx.add (he.add hm))

theorem Rapid.pairFee (hb : 0 < b) : Rapid (Narrow.pairFee b) := by
  have he := Rapid.pinFee hb
  have hm := (Rapid.gap zero_lt_one (by norm_num : (1:ℝ)<2)).micro
  exact (Rapid.markFee hb).add (((he.add he).add hm).add (he.add hm))

theorem Rapid.remoteHit (hb : 0 < b) : Rapid (Narrow.remoteHit b) := by
  let A := windowFactor 2 * (144 * irCost * 1)
  have hA : 0 ≤ 2*A^2/(4*rootFactor) :=
    div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      (mul_nonneg (by norm_num) rootFactor_pos.le)
  have hm := (Poly.crossing (show (0:ℝ)<2 by norm_num)).micro
  have hq := Rapid.micro_ratio (show (0:ℝ)<2 by norm_num) (show 0 < b+15 by linarith)
  apply (((Poly.const hA).mul (Poly.clock.pow 80)).mul_rapid
    (hq.mul hm).square).bound
  filter_upwards [radius_bounds (show 0 < b+15 by linarith),CutoffRange.eventually] with t h ht
  have hp : 0 < (radius (b+15) t:ℝ) := by exact_mod_cast (show
      0 < radius (b+15) t by have := h.1; omega)
  have hh := markThreshold_pos ht.pos
  unfold Narrow.remoteHit hitLoss hitNumerator
  refine ⟨by positivity,?_⟩
  apply (div_le_div_of_nonneg_left (by positivity)
    (mul_pos hh (sq_pos_of_pos hp))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (le_add_of_nonneg_left zero_le_one) 2)
      hh.le)).trans_eq
  change 2 * (A * ((smallRadius 2 t:ℝ)^2 * crossingLog (smallRadius 2 t)))^2 /
      (markThreshold t * (radius (b+15) t:ℝ)^2) =
    2*A^2/(4*rootFactor) * T t ^ 80 *
      ((smallRadius 2 t:ℝ)^2 / radius (b+15) t * crossingLog (smallRadius 2 t))^2
  rw [markThreshold]
  have h₀ := rootFactor_pos
  have h₁ := ht.pos
  field_simp
  ring

theorem Rapid.le_neg (h : Rapid f) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, 0 ≤ f t ∧ f t ≤ 1 / T t^n := by
  filter_upwards [h n,CutoffRange.eventually] with t hf ht
  exact ⟨hf.1,(le_div_iff₀ (pow_pos ht.pos n)).mpr hf.2⟩

theorem price_root_eventually :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Physical.Window t s → RootBound (betaC-s) rootFactor := by
  filter_upwards [(eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with t ht s h
  exact root_bound (half_pos critical_point_bounds.1) (by linarith only [ht,h.2.1])

end
end IsingLattice.Narrow
