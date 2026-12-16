import Ising4D.formal.ExteriorLimit
import Ising4D.formal.RateResponse
import Ising4D.formal.PinBubble

/-!
# A bounded bubble ratio on the entire physical window

Sliding at the colder temperature pays for replacing its full bubble
by the one at a shorter clock. That radius fits inside a warmer
cutoff. This comparison needs neither a limiting slope nor a lower
bound for each annulus.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Narrow PalmEstimate Depleted Cylinder Charges
open scoped Classical Topology

variable {t s K : ℝ} {a b : Site}

def span := 2*Gest.tinyFactor

theorem span_pos : 0 < span := mul_pos zero_lt_two Gest.tinyFactor_pos

theorem window_total :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → B s ≤ span * B t := by
  filter_upwards [eventually_prefix (Gest.tiny_fraction zero_lt_one),
    eventually_prefix (Gest.tiny_bounds zero_lt_one),radius_bounds zero_lt_one,
    cutoff zero_lt_one,price_time] with t hg hs' hr hc ht s hs
  have h := hs' s ⟨hs.1,hs.2.1⟩
  have hp := (ht s hs).valid.pos
  have hq : 0 < (radius 1 t:ℝ) := by
    exact_mod_cast (show 0 < radius 1 t by have := hr.1; omega)
  have hu : 0 < (Gest.tiny 1 s:ℝ) := by
    exact_mod_cast (show 0 < Gest.tiny 1 s by have := h.1; omega)
  have hl : Gest.tiny 1 s ≤ radius 1 t := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [← Real.log_le_log_iff hu hq]
    linarith only [hp,h.2.2,hr.2.2.2.1,hs.2.2]
  have he := hg s ⟨hs.1,hs.2.1⟩ s le_rfl
  have hm := (ht s hs).large
  have hw : √(B t) ≤ B t :=
    (sqrt_le_iff.mpr ⟨zero_le_one.trans hm,le_self_pow₀ hm (by decide)⟩)
  refine he.trans ((mul_le_mul_of_nonneg_left
    (bubble_mono (G (betaC-s)) hl) Gest.tinyFactor_pos.le).trans ?_)
  rw [span,mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hw,(abs_le.mp (hc s hs)).2])
    Gest.tinyFactor_pos.le

theorem poleRoot_exact (j : Fin 4) (t : ℝ) : maxRadius (poleRoot j t) = radius 350 t := by
  refine le_antisymm (poleRoot_size j t) ?_
  have h := (mem_box.mp (maxRadius_le.mp (le_refl (maxRadius (poleRoot j t))))) j
  simp only [poleRoot,Sliding.ray,if_true] at h
  unfold poleRoot
  omega

theorem poleRoot_separated (j : Fin 4) (t : ℝ) :
    Separated t (poleRoot j t) (-poleRoot j t) := by
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · rw [poleRoot_exact]
    omega
  · rw [maxRadius_neg,poleRoot_exact]
    omega
  · refine ⟨poleRoot_gap j t,?_⟩
    rw [sub_neg_eq_add,two_mul]
    exact (maxRadius_add_le _ _).trans (Nat.add_le_add (poleRoot_size j t) (poleRoot_size j t))

theorem survivor_cap (h : PriceRegion t s) (a b : Site) :
    |survivor t s a b| ≤ 1 := by
  obtain ⟨hγ,_,hg⟩ := h.cut.subcritical
  exact le_of_tendsto' (Gest.earlierPrice_tendsto t hγ hg a b).abs fun S =>
    (palmWeights hγ hg 0).avg_abs fun Q => Gest.finiteApart_cap hγ hg _ _ _

theorem price_match (h : PriceTime t s)
    (ht : B s ≤ span * B t) (he : K * B t * relative t ≤ √(B t))
    (hw : |windowPrice t s - g (betaC-t)| ≤ K*relative t / B t) :
    B t * |windowPrice t s - g (betaC-t)| ≤ budget t s ∧
    |windowLoss t s - loss t s| ≤ span * budget t s := by
  have hB := zero_lt_one.trans_le h.large
  have hd := times_relative hB he
  have hb : B t * |windowPrice t s - g (betaC-t)| ≤ budget t s := by
    rw [mul_comm]
    exact ((le_div_iff₀ hB).mp hw).trans (hd.trans (budget_majorant t s))
  refine ⟨hb,?_⟩
  rw [windowLoss,loss,← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h.mono)]
  exact (mul_le_mul_of_nonneg_left ((sub_le_self _ hB.le).trans ht)
    (abs_nonneg _)).trans ((le_of_eq (by ring) :
      _ ≤ span * (B t * |windowPrice t s - g (betaC-t)|)).trans
        (mul_le_mul_of_nonneg_left hb span_pos.le))

end
end IsingLattice.Thermal.Physical
