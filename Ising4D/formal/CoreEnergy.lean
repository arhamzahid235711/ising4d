import Ising4D.formal.FourierProjection

/-!
# Cubic Fourier mass of the short spatial piece

A single use of the full spin square sum here loses a logarithm at
criticality. Split the box at one eighth of its radius. Each outer
annulus has bounded square sum. The short piece enters an induction
in which the factor four from the cubic inequality is harmless.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter MeasureTheory
open scoped Topology

variable {ν : Measure Frequency} [IsFiniteMeasure ν] {β I : ℝ} {m n : ℕ}

def coreCoeff (I : ℝ) := 512 * cellVolume * I * (41*I)^2

theorem coreCoeff_nonneg (hI : 0 ≤ I) : 0 ≤ coreCoeff I := by
  have h := cellVolume_pos
  unfold coreCoeff
  positivity

theorem cubic_add (x y : ℝ) : |x+y|^3 ≤ 4 * (|x|^3 + |y|^3) := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x y) 3).trans ?_
  have h := mul_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y)) (sq_nonneg (|x|-|y|))
  linarith only [h]

theorem cubic_three (x y z : ℝ) :
    |x+y+z|^3 ≤ 16 * (|x|^3 + |y|^3 + |z|^3) := by
  linarith only [cubic_add (x+y) z,cubic_add x y,pow_nonneg (abs_nonneg z) 3]

theorem annular_cubic (hν : FourierCell ν) (hβ : 0 ≤ β) (hir : InfraredMajorant β I)
    (hm : m ≤ n) (hn : (n:ℝ)+1 ≤ 8*((m:ℝ)+1)) :
    ∫ k, |spectrum (annularRow β m n) k|^3 ∂ν ≤ (coreCoeff I/8) * ((n:ℝ)+1)^2 := by
  have hI := zero_le_one.trans (hir.one_le hβ)
  have hc := cellVolume_pos
  refine ((annular_bound hβ hir hm).cubic hν).trans ?_
  have hh : ((n:ℝ)+1)^2 / ((m:ℝ)+1)^2 ≤ 64 := by
    rw [div_le_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ (by positivity) hn 2).trans_eq (by ring)
  have h := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ cellVolume * I * (41*I)^2 * ((n:ℝ)+1)^2)
  unfold coreCoeff
  convert h using 1 <;> ring

theorem small_cubic (hν : FourierCell ν) (hβ : 0 ≤ β) (hir : InfraredMajorant β I)
    (hn : n < 8) : ∫ k, |spectrum (truncRow β n) k|^3 ∂ν ≤ coreCoeff I * ((n:ℝ)+1)^2 := by
  have hc := cellVolume_pos
  have hi := hir.one_le hβ
  refine ((trunc_bound hβ hir n).cubic hν).trans ?_
  have h : (n:ℝ)+1 ≤ 8 := by exact_mod_cast (show n+1 ≤ 8 from hn)
  have h' : ((n:ℝ)+1)^2 ≤ 512*I := (pow_le_pow_left₀ (by positivity) h 2).trans
    (by linarith only [hi])
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left h'
    (by positivity : 0 ≤ cellVolume * (41*I)^2 * ((n:ℝ)+1)^2)).trans_eq
      (by unfold coreCoeff; ring))

theorem split_cubic (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (hm : m ≤ n) :
    ∫ k, |spectrum (truncRow β n) k|^3 ∂ν ≤
      4 * ((∫ k, |spectrum (truncRow β m) k|^3 ∂ν) +
        ∫ k, |spectrum (annularRow β m n) k|^3 ∂ν) := by
  have hi := (trunc_bound hβ hir m).integrable_power (ν := ν) 3
  have hj := (annular_bound hβ hir hm).integrable_power (ν := ν) 3
  rw [←integral_add hi hj,←integral_const_mul]
  refine integral_mono ((trunc_bound hβ hir n).integrable_power 3) ((hi.add hj).const_mul 4) ?_
  intro k
  have h := cubic_add (spectrum (truncRow β m) k) (spectrum (annularRow β m n) k)
  rwa [show spectrum (truncRow β m) k + spectrum (annularRow β m n) k =
    spectrum (truncRow β n) k by rw [annular_transform]; ring] at h

theorem core_energy (hν : FourierCell ν) (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (n : ℕ) :
    ∫ k, |spectrum (truncRow β n) k|^3 ∂ν ≤ coreCoeff I * ((n:ℝ)+1)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 8
    · exact small_cubic hν hβ hir hn
    let m := n/8
    have hm : m < n := by unfold m; omega
    have h1 : (n:ℝ)+1 ≤ 8*((m:ℝ)+1) := by
      exact_mod_cast (show n+1 ≤ 8*(m+1) by unfold m; omega)
    have h2 : 4*((m:ℝ)+1) ≤ (n:ℝ)+1 := by
      exact_mod_cast (show 4*(m+1) ≤ n+1 by unfold m; omega)
    have hc := coreCoeff_nonneg (zero_le_one.trans (hir.one_le hβ))
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) hc
    have h4 := mul_nonneg hc (sq_nonneg ((n:ℝ)+1))
    linarith only [split_cubic (ν := ν) hβ hir hm.le,ih m hm,
      annular_cubic hν hβ hir hm.le h1,h3,h4]

end
end IsingLattice.Spectral
