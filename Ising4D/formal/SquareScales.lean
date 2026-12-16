import Ising4D.formal.SquareLattice
import Ising4D.formal.RateTime

/-!
# Power radii for the square estimate

Take four intermediate radii well inside the mark region. Two
detect the local intersection, one starts the exterior hit test,
and one excludes the first independent arm near the mark.
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

def sqLow (t : ℝ) := rounded (T t/512)
def sqTest (t : ℝ) := rounded (T t/256)
def sqEnd (t : ℝ) := rounded (T t/128)
def sqClear (t : ℝ) := rounded (T t/16)
def sqRadius (t : ℝ) := radius 360 t
def sqGap (t : ℝ) := logGap (sqTest t) (sqEnd t)
def sqPrice (t : ℝ) := logPrice (sqTest t) (sqEnd t)

structure SquareScales (t : ℝ) : Prop where
  clock : 4096 ≤ T t
  low : 2 ≤ sqLow t
  test : 2*sqLow t ≤ sqTest t
  last : sqTest t < sqEnd t
  clear : 4*sqEnd t ≤ sqClear t
  room : 2*sqClear t ≤ sqRadius t
  price : T t/1024 ≤ sqGap t
  lower₁ : T t/1024 ≤ log (sqLow t)
  upper₁ : log (sqLow t) ≤ T t/512
  lower₂ : T t/256-1 ≤ log (sqTest t)
  upper₂ : log (sqTest t) ≤ T t/256
  lower₃ : T t/256 ≤ log (sqEnd t)
  upper₃ : log (sqEnd t) ≤ T t/128
  lower₄ : T t/16-1 ≤ log (sqClear t)
  upper₄ : log (sqClear t) ≤ T t/16
  lo : T t/4 ≤ log (sqRadius t)
  hi : log (sqRadius t) ≤ T t/2
  ceiling : sqRadius t ≤ rho t

theorem square_scales : ∀ᶠ t in 𝓝[>] 0, SquareScales t := by
  filter_upwards [T_atTop.eventually_ge_atTop 4096,radius_bounds (show (0:ℝ)<360 by norm_num)]
    with t ht hr
  obtain ⟨hl,h₁,h₁'⟩ := rounded_log (show 1 ≤ T t/512 by linarith)
  obtain ⟨hm,h₂,h₂'⟩ := rounded_log (show 1 ≤ T t/256 by linarith)
  obtain ⟨hp,h₃,h₃'⟩ := rounded_log (show 1 ≤ T t/128 by linarith)
  obtain ⟨hd,h₄,h₄'⟩ := rounded_log (show 1 ≤ T t/16 by linarith)
  obtain ⟨hu,_,_,h₅,h₅',hρ⟩ := hr
  have hl' := lt_of_lt_of_le (by norm_num : 0 < (2:ℕ)) hl
  have hm' := lt_of_lt_of_le (by norm_num : 0 < (2:ℕ)) hm
  have hp' := lt_of_lt_of_le (by norm_num : 0 < (2:ℕ)) hp
  have hd' := lt_of_lt_of_le (by norm_num : 0 < (2:ℕ)) hd
  have hu' := lt_of_lt_of_le (by norm_num : 0 < (2:ℕ)) hu
  have ht₂ := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have ht₄ := log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  refine ⟨ht,hl,?_,?_,?_,?_,?_,?_,h₁',h₂,h₂',?_,h₃',h₄,h₄',h₅,h₅',hρ⟩
  · exact_mod_cast ratio_from_log hl' hm' (show (0:ℝ)<2 by norm_num)
      (by linarith only [ht,h₁',h₂,ht₂])
  · unfold sqTest sqEnd
    exact lt_from_log hm' hp' (by linarith only [ht,h₂',h₃])
  · exact_mod_cast ratio_from_log hp' hd' (show (0:ℝ)<4 by norm_num)
      (by linarith only [ht,h₃',h₄,ht₄])
  · exact_mod_cast ratio_from_log hd' hu' (show (0:ℝ)<2 by norm_num)
      (by linarith only [ht,h₄',h₅,ht₂])
  · unfold sqGap sqTest sqEnd logGap
    exact le_min (by linarith only [ht,h₂',h₃]) (by linarith only [ht,h₃])
  · unfold sqLow
    linarith only [ht,h₁]
  · unfold sqEnd
    linarith only [ht,h₃]

theorem SquareScales.test_pos (h : SquareScales t) : 2 ≤ sqTest t := by
  have := h.low; have := h.test; omega

theorem SquareScales.end_pos (h : SquareScales t) : 0 < sqEnd t := by
  have := h.last; omega

theorem SquareScales.clear_pos (h : SquareScales t) : 0 < sqClear t := by
  have := h.end_pos; have := h.clear; omega

theorem SquareScales.radius_pos (h : SquareScales t) : 0 < sqRadius t := by
  have := h.clear_pos; have := h.room; omega

theorem SquareScales.low_pos (h : SquareScales t) : 0 < sqLow t := by
  have := h.low; omega

theorem SquareScales.T_pos (h : SquareScales t) : 0 < T t := by
  linarith only [h.clock]

/-- The threshold at the much smaller comparison endpoint still
dominates a fixed positive inverse logarithmic power. -/
theorem SquareScales.threshold (h : SquareScales t) (hw : Window t s) :
    ((1:ℝ)/128)^8 ≤ Narrow.threshold s * log (2+(sqEnd t:ℝ))^(8:ℝ) := by
  have ht := h.T_pos
  have hs := ht.trans_le (T_antitone hw.1 hw.2.1)
  have hp := h.end_pos
  have hl := h.lower₃.trans (log_le_log (by positivity) (le_add_of_nonneg_left zero_le_two))
  rw [Narrow.threshold,show (8:ℝ) = ↑(8:ℕ) by norm_num,rpow_natCast,
    div_mul_eq_mul_div,← mul_pow,← div_pow]
  exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hs).mpr
    (by linarith only [hw.2.2,hl,ht])) _

theorem sqPrice_pos (t : ℝ) : 0 < sqPrice t := exp_pos _

theorem square_inputs : ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    PinFamily (betaC-s) (sqTest t) (sqEnd t) (sqPrice t) (threshold s) ∧
    ∀ o, Comparison (betaC-s) o (fun _ => (chi (betaC-s))⁻¹) (sqTest t) (sqTest t)
      (sqEnd t) (sqPrice t) := by
  have hA : (0:ℝ) < 8 := by norm_num
  have hc : (0:ℝ) < (1/128)^8 := by positivity
  obtain ⟨J,hJ⟩ := pin_family hA zero_lt_one hc hA.le
  obtain ⟨L,hL⟩ := admissible_gap hA zero_lt_one hc hA.le
  filter_upwards [square_scales,CutoffRange.eventually,grid_cutoff,
    T_atTop.eventually_ge_atTop (256*max J L),
    (eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t h ht hcut hmax hβ s hw
  have hP : sqEnd t ≤ rho t := by
    have := h.clear; have := h.room; have := h.ceiling; omega
  have hM := uniform_cutoff (hcut.restrict ht.1.le hP) hw.2.1
  have hm : 1 ≤ sqTest t := by have := h.test_pos; omega
  have hj : max J L ≤ log (sqEnd t) := by linarith only [hmax,h.lower₃]
  have hg : log (sqEnd t)^(1:ℝ) ≤ 8*logGap (sqTest t) (sqEnd t) := by
    rw [rpow_one]
    change _ ≤ 8*sqGap t
    linarith only [h.price,h.upper₃]
  have hξ := threshold_pos (ht.pos.trans_le (T_antitone hw.1 hw.2.1))
  exact ⟨hJ hw.1 (hw.2.1.trans hβ) hM hm h.last (le_trans (le_max_left _ _) hj)
      hg hξ.le (h.threshold hw),
    fun o => hL o _ hw.1 (hw.2.1.trans hβ) hM hm h.last (le_trans (le_max_right _ _) hj)
      hg (.inl rfl)⟩

end
end IsingLattice.Thermal.Physical
