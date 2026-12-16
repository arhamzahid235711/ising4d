import Ising4D.formal.SpinCosine
import Ising4D.formal.CoordinateFlip
import Ising4D.formal.MomentRadius

/-!
# The small-frequency expansion with its fourth-order error

Second moments are exactly isotropic, by coordinate reflections and
permutations of the free lattice. Two finite Cauchy–Schwarz estimates
then give a uniform error in terms of a single axial fourth moment.
-/

namespace IsingLattice.Spectral
noncomputable section
open Finset Endpoint

variable {β : ℝ}

theorem cosine_remainder (x : ℝ) :
    |Real.cos x - (1-x^2/2)| ≤ 3*x^4 ∧ |Real.cos x - 1| ≤ 2*x^2 := by
  by_cases hx : |x| ≤ 1
  · have h := Real.cos_bound hx
    rw [←abs_pow,abs_of_nonneg (by positivity : 0 ≤ x^4)] at h
    have h1 : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
    have h2 : x^4 ≤ x^2 := by nlinarith only [h1,sq_nonneg x]
    have hp : 0 ≤ x^4 := by positivity
    constructor
    · linarith only [h,hp]
    · exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h,h2,hp])
  · have h1 : 1 ≤ x^2 := by simpa using pow_le_pow_left₀ zero_le_one (not_le.mp hx).le 2
    have h2 : x^2 ≤ x^4 := by nlinarith only [h1,sq_nonneg (x^2-1)]
    have hc := abs_le.mp (Real.abs_cos_le_one x)
    constructor <;> exact abs_le.mpr (by constructor <;> linarith only [hc,h1,h2])

theorem orientation_error (k : Frequency) : |orientation k - 1| ≤ square k / 2 := by
  have h := sum_le_sum (s := univ) fun i _ => (cosine_remainder (k i)).2
  have ha := (abs_sum_le_sum_abs _ _).trans h
  rw [sum_sub_distrib,←mul_sum] at ha
  norm_num at ha
  rw [orientation,show (∑ i, Real.cos (k i))/4 - 1 =
    ((∑ i, Real.cos (k i)) - 4)/4 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  unfold square
  linarith only [ha]

theorem cross_zero (hβ : 0 ≤ β) (hs : Summable (G β)) {i j : Fin 4} (hij : i ≠ j) :
    HasSum (fun x => (x i : ℝ)*(x j : ℝ)*G β x) 0 := by
  have h : Summable (fun x => (x i : ℝ)*(x j : ℝ)*G β x) := by
    refine Summable.of_norm_bounded _
      ((axialMoment_summable hβ hs i 2).add (axialMoment_summable hβ hs j 2)) ?_
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (G_nonneg hβ _),←add_mul]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) (G_nonneg hβ x)
    unfold coordinatePower
    constructor <;> nlinarith [sq_nonneg ((x i:ℝ)-(x j:ℝ)),sq_nonneg ((x i:ℝ)+(x j:ℝ))]
  have he : ∑' x, (x i : ℝ)*(x j : ℝ)*G β x = -∑' x, (x i : ℝ)*(x j : ℝ)*G β x := by
    nth_rw 1 [← (flipAxis i).tsum_eq]
    rw [←tsum_neg]
    refine tsum_congr fun x => ?_
    rw [G_flip hβ i x]
    simp [flipAxis,Ne.symm hij]
  exact (show (∑' x, (x i : ℝ)*(x j : ℝ)*G β x) = 0 by linarith) ▸ h.hasSum

theorem phase_second (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) (a : Fin 4) :
    HasSum (fun x => phase k x ^ 2 * G β x) (square k * axialMoment a 2 β) := by
  let f := fun i j (x : Site) => k i * (x i:ℝ) * (k j * (x j:ℝ)) * G β x
  have hf (i j : Fin 4) : HasSum (f i j) (if i = j then (k i)^2 * axialMoment a 2 β else 0) := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,axialMoment_relabel hβ a i]
      refine ((axialMoment_summable hβ hs i 2).hasSum.mul_left ((k i)^2)).congr_fun ?_
      intro x
      unfold f coordinatePower
      ring
    · have ht := (cross_zero hβ hs h).mul_left (k i * k j)
      rw [if_neg h,mul_zero] at *
      refine ht.congr_fun ?_
      intro x
      unfold f
      ring
  have hi (i : Fin 4) : HasSum (fun x => ∑ j, f i j x) ((k i)^2 * axialMoment a 2 β) := by
    simpa using hasSum_sum (s := univ) (f := f i) (fun j _ => hf i j)
  rw [square,sum_mul]
  refine (hasSum_sum (s := univ) (f := fun i x => ∑ j, f i j x) (fun i _ => hi i)).congr_fun ?_
  intro x
  simp only [phase,pow_two,sum_mul,mul_sum,f]
  exact sum_comm

theorem phase_fourth (k : Frequency) (x : Site) :
    phase k x ^ 4 ≤ 4 * (square k)^2 * (∑ j, coordinatePower j 4 x) := by
  have h : phase k x ^ 2 ≤ square k * ∑ j, (x j:ℝ)^2 :=
    sum_mul_sq_le_sq_mul_sq univ k (fun i => (x i:ℝ))
  have h' : (∑ i, (x i:ℝ)^2)^2 ≤ 4 * ∑ i, coordinatePower i 4 x := by
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 4 => (1:ℝ)) (fun i => (x i:ℝ)^2)
    norm_num [coordinatePower,←pow_mul] at hh ⊢
    exact hh
  rw [show phase k x^4 = (phase k x^2)^2 by ring]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans_eq (by ring)

/-- No positivity of the Fourier transform is used. -/
theorem transform_taylor (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) (a : Fin 4) :
    |spinTransform k β - (chi β - square k * axialMoment a 2 β / 2)| ≤
      48 * square k ^ 2 * axialMoment a 4 β := by
  have h := (wave_summable hβ hs k).hasSum.sub
    (hs.hasSum.sub ((phase_second hβ hs k a).div_const 2))
  have he := (even_sum a hβ hs 4).mul_left (12 * square k ^ 2)
  have hb (x : Site) : |wave k x * G β x - (G β x - phase k x ^ 2 * G β x / 2)| ≤
      (12 * square k ^ 2) * ((∑ i, coordinatePower i 4 x) * G β x) := by
    rw [show wave k x * G β x - (G β x - phase k x ^ 2 * G β x / 2) =
      (Real.cos (phase k x) - (1 - phase k x ^ 2 / 2)) * G β x by unfold wave; ring,
      abs_mul,abs_of_nonneg (G_nonneg hβ x),←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((cosine_remainder _).1.trans ?_) (G_nonneg hβ x)
    exact (mul_le_mul_of_nonneg_left (phase_fourth k x) (by norm_num : (0:ℝ)≤3)).trans_eq (by ring)
  have h1 := hasSum_le (fun x => (le_abs_self _).trans (hb x)) h he
  have h2 := hasSum_le (fun x => (neg_le_abs _).trans (hb x)) h.neg he
  unfold spinTransform chi
  exact abs_le.mpr (by constructor <;> linarith only [h1,h2])

end
end IsingLattice.Spectral
