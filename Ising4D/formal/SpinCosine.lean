import Ising4D.formal.BubbleClock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Fourier response of the free nearest-neighbour model

The Fourier convention is exp(i k·x). The sine transform vanishes by
symmetry. The cosine transform divided by χ is the characteristic
function of the free endpoint. A product of two such laws includes the
phase of the marked root bond, which survives as an orientation average.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Finset Endpoint Thermal
open scoped Topology

abbrev Frequency := Fin 4 → ℝ

def square (k : Frequency) := ∑ i, (k i)^2
def phase (k : Frequency) (x : Site) := ∑ i, k i * (x i : ℝ)
def wave (k : Frequency) (x : Site) := Real.cos (phase k x)
def sine (k : Frequency) (x : Site) := Real.sin (phase k x)
def spinTransform (k : Frequency) (β : ℝ) := ∑' x, wave k x * G β x
def ratio (k : Frequency) (β : ℝ) := spinTransform k β / chi β
def orientation (k : Frequency) := (∑ i, Real.cos (k i)) / 4

theorem square_nonneg (k : Frequency) : 0 ≤ square k :=
  sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem phase_add (k : Frequency) (x y : Site) :
    phase k (x+y) = phase k x + phase k y := by
  simp [phase,mul_add,sum_add_distrib]

@[simp] theorem phase_sub (k : Frequency) (x y : Site) :
    phase k (x-y) = phase k x - phase k y := by
  simp [phase,mul_sub,sum_sub_distrib]

@[simp] theorem phase_neg (k : Frequency) (x : Site) : phase k (-x) = -phase k x := by
  simp [phase,sum_neg_distrib]

@[simp] theorem phase_step (k : Frequency) (i : Fin 4) : phase k (step i) = k i := by
  simp [phase, step]

@[simp] theorem wave_neg (k : Frequency) (x : Site) : wave k (-x) = wave k x := by
  simp [wave]

theorem wave_bound (k : Frequency) (x : Site) : |wave k x| ≤ 1 := Real.abs_cos_le_one _

theorem orientation_bound (k : Frequency) : |orientation k| ≤ 1 := by
  rw [orientation, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun i _ => Real.abs_cos_le_one (k i))).trans (by norm_num)

theorem directions_wave (k : Frequency) (C : ℝ) :
    directions (fun e => wave k e * C) = 8 * orientation k * C := by
  simp only [directions,wave,phase_neg,Real.cos_neg,phase_step,sum_add_distrib,← sum_mul,orientation]
  ring

variable {β : ℝ}

theorem wave_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) :
    Summable (fun x => wave k x * G β x) := by
  apply Summable.of_norm_bounded _ hs
  intro x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (G_nonneg hβ _)]
  exact mul_le_of_le_one_left (G_nonneg hβ _) (wave_bound k _)

theorem transform_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) :
    |spinTransform k β| ≤ chi β := by
  rw [← Real.norm_eq_abs, spinTransform]
  have h := IsingCurrent.summable_real_norm (wave_summable hβ hs k)
  refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum ?_ hs)
  intro x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (G_nonneg hβ _)]
  exact mul_le_of_le_one_left (G_nonneg hβ _) (wave_bound k _)

theorem ratio_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) :
    |ratio k β| ≤ 1 := by
  rw [ratio,abs_div,abs_of_pos (chi_pos hβ hs),div_le_iff₀ (chi_pos hβ hs),one_mul]
  exact transform_bound hβ hs k

theorem sine_hasSum (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) :
    HasSum (fun x => sine k x * G β x) 0 := by
  have h : Summable (fun x => sine k x * G β x) := by
    apply Summable.of_norm_bounded _ hs
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (G_nonneg hβ _)]
    exact mul_le_of_le_one_left (G_nonneg hβ _) (Real.abs_sin_le_one _)
  have h' : ∑' x, sine k x * G β x = -∑' x, sine k x * G β x := by
    nth_rw 1 [← (Equiv.neg Site).tsum_eq]
    rw [← tsum_neg]
    exact tsum_congr fun x => by simp [sine, G_neg hβ]
  exact (show (∑' x, sine k x * G β x) = 0 by linarith) ▸ h.hasSum

theorem shifted_wave (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) (v : Site) :
    ∑' x, wave k (v-x) * G β x = wave k v * spinTransform k β := by
  have h := ((wave_summable hβ hs k).hasSum.mul_left (wave k v)).add
    ((sine_hasSum hβ hs k).mul_left (sine k v))
  rw [mul_zero,add_zero] at h
  exact (h.congr_fun (g := fun x => wave k (v-x) * G β x) fun x => by
    simp only [wave, sine, phase_sub, Real.cos_sub]
    ring).tsum_eq

/-- Translation of the second root produces a bond phase. A further
shift z will permit direct integration of a three-fold convolution. -/
theorem shifted_testMass (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) (e z : Site) :
    testMass (majorant (G β)) (fun v => wave k (v-z)) e =
      wave k (e+z) * spinTransform k β ^ 2 := by
  have hm := majorant_bounded (G_nonneg hβ) hs (φ := fun v => wave k (v-z))
    (fun _ => wave_bound k _) e
  rw [testMass,hm.tsum_prod]
  calc
    _ = ∑' x, (wave k (e+z-x) * G β x) * spinTransform k β := by
      refine tsum_congr fun x => ?_
      rw [← (Equiv.addRight e).tsum_eq]
      conv_rhs => rw [← wave_neg,neg_sub,mul_right_comm, ← shifted_wave hβ hs k (x-(e+z)), ← tsum_mul_right]
      refine tsum_congr fun y => ?_
      change wave k (x-(y+e)-z) * (G β (x-0) * G β (y+e-e)) =
        wave k (x-(e+z)-y) * G β y * G β x
      rw [sub_zero,add_sub_cancel_right,show x-(y+e)-z = x-(e+z)-y by abel]
      ring
    _ = _ := by
      rw [tsum_mul_right,shifted_wave hβ hs]
      ring

theorem unrestricted_wave (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) :
    unrestrictedEndpoint β (wave k) = orientation k * ratio k β ^ 2 := by
  have h : testMass (majorant (G β)) (wave k) =
      fun e => wave k e * spinTransform k β ^ 2 := by
    funext e
    simpa using shifted_testMass hβ hs k e 0
  rw [unrestrictedEndpoint,h,directions_wave,ratio]
  field_simp [(chi_pos hβ hs).ne']
  ring

theorem transform_hasDerivAt (hβ : 0 < β) (hs : Summable (G β)) (k : Frequency) :
    HasDerivAt (spinTransform k) (deriv chi β * conditionedEndpoint β (wave k)) β := by
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hβ.le hs
  rw [(chi_hasDerivAt_of_summable hβ hs).deriv,conditionedEndpoint,mul_assoc,
    mul_div_cancel₀ _ (q_pos hβ.le hs).ne']
  exact bounded_G_hasDerivAt hβ hbg hg (wave_bound k)

/-- The normalised derivative differs from the scalar quadratic
response by exactly the defect of a bounded displacement test. -/
theorem transform_defect (hβ : 0 < β) (hs : Summable (G β)) (k : Frequency) :
    deriv (spinTransform k) β / deriv chi β - orientation k * ratio k β ^ 2 =
      conditionedEndpoint β (wave k) - unrestrictedEndpoint β (wave k) := by
  rw [unrestricted_wave hβ.le hs]
  exact congrArg (· - orientation k * ratio k β ^ 2) (bounded_G_div_chi hβ hs (wave_bound k))

end
end IsingLattice.Spectral
