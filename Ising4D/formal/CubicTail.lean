import Ising4D.formal.CoreEnergy
import Ising4D.formal.FourierCubic

/-!
# The high-frequency cubic tail without a Fourier infrared hypothesis

Take W ≥ 1. The central approximation will hold for |k|√χ ≤ W⁵.
In real space cut at √χ/W and √χ W. The core costs χ/W² in cubic
mass by induction. The outer piece costs the same by its pointwise
size. The annulus has square mass O(W²), and a uniform high-frequency
bound O(χ/W⁴) by the coordinate variation estimate.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter MeasureTheory
open scoped Topology

variable {ν : Measure Frequency} [IsFiniteMeasure ν] {β I W : ℝ} {m n : ℕ}

structure ShellCuts (β W : ℝ) (m n : ℕ) : Prop where
  order : m ≤ n
  short_lower : chi β / W^2 ≤ ((m:ℝ)+1)^2
  short_upper : ((m:ℝ)+1)^2 ≤ 4*chi β / W^2
  long_lower : chi β * W^2 ≤ ((n:ℝ)+1)^2
  long_upper : (n:ℝ)+1 ≤ 2*Real.sqrt (chi β)*W

theorem shell_cuts (hW : 1 ≤ W) (hc : W^2 ≤ chi β) : ∃ m n, ShellCuts β W m n := by
  let u := Real.sqrt (chi β) / W
  let v := Real.sqrt (chi β) * W
  have hw := zero_lt_one.trans_le hW
  have hχ := (pow_pos hw 2).le.trans hc
  have hu : 1 ≤ u := (one_le_div hw).mpr ((Real.le_sqrt hw.le hχ).mpr hc)
  have huv : u ≤ v := (div_le_self (Real.sqrt_nonneg _) hW).trans
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) hW)
  have hv := hu.trans huv
  have hu' : u^2 = chi β / W^2 := by unfold u; rw [div_pow,Real.sq_sqrt hχ]
  have hv' : v^2 = chi β * W^2 := by unfold v; rw [mul_pow,Real.sq_sqrt hχ]
  have hu0 := zero_le_one.trans hu
  have hv0 := zero_le_one.trans hv
  have huo := Nat.floor_le hu0
  have hvo := Nat.floor_le hv0
  refine ⟨⌊u⌋₊,⌊v⌋₊,Nat.floor_mono huv,?_,?_,?_,?_⟩
  · rw [← hu']
    exact pow_le_pow_left₀ hu0 (Nat.lt_floor_add_one _).le 2
  · have h : (⌊u⌋₊:ℝ)+1 ≤ 2*u := by linarith only [huo,hu]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq
      (by rw [mul_pow,hu']; ring)
  · rw [←hv']
    exact pow_le_pow_left₀ hv0 (Nat.lt_floor_add_one _).le 2
  · rw [mul_assoc]
    change _ ≤ 2*v
    linarith only [hvo,hv]

def highCoeff (I : ℝ) := 16 * (4*coreCoeff I + 8*lineConst I*cellVolume*I + cellVolume*I)

theorem highCoeff_nonneg (hI : 0 ≤ I) : 0 ≤ highCoeff I := by
  have hc := coreCoeff_nonneg hI
  have hl := lineConst_nonneg hI
  have hp := cellVolume_pos
  unfold highCoeff
  positivity

def highEnvelope (β I W : ℝ) (m n : ℕ) (k : Frequency) :=
  (16 / chi β) * (|spectrum (truncRow β m) k|^3 +
    (8 * lineConst I * chi β / W^4) * spectrum (annularRow β m n) k ^ 2 +
    |spectrum (outerRow β n) k|^3)

theorem highEnvelope_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (hI : 0 ≤ I)
    (W : ℝ) (m n : ℕ) (k : Frequency) : 0 ≤ highEnvelope β I W m n k := by
  have hc := chi_pos hβ hs
  have hl := lineConst_nonneg hI
  unfold highEnvelope
  positivity

theorem highEnvelope_integrable (hβ : 0 ≤ β) (hs : Summable (G β))
    (hir : InfraredMajorant β I) (h : ShellCuts β W m n) :
    Integrable (highEnvelope β I W m n) ν := by
  have h1 := (trunc_bound hβ hir m).integrable_power (ν := ν) 3
  have h2 := (annular_chi hβ hs hir h.order).integrable_square (ν := ν)
  have h3 := (outer_bound hβ hs hir n).integrable_power (ν := ν) 3
  exact ((h1.add (h2.const_mul _)).add h3).const_mul _

theorem highEnvelope_dominates (hβ : 0 ≤ β) (hs : Summable (G β))
    (hir : InfraredMajorant β I) (hW : 0 < W) (h : ShellCuts β W m n)
    {k : Frequency} (hk : k ∈ zone) (hf : W^10 < scaled k β) :
    |density β k| ≤ highEnvelope β I W m n k := by
  have hc := chi_pos hβ hs
  have hmid : |spectrum (annularRow β m n) k|^3 ≤
      (8*lineConst I * chi β/W^4) * spectrum (annularRow β m n) k ^ 2 := by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (annular_high hβ hs hir hk hW hf h.order h.long_upper)
      (sq_nonneg _)
  rw [density_eq hβ hs,abs_mul,abs_mul,abs_inv,abs_of_pos hc,abs_pow,
    three_transforms hβ hs m n,highEnvelope,div_eq_mul_inv,mul_comm 16,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_of_le_one_left (by positivity) (orientation_bound k)).trans ?_
  exact (cubic_three _ _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hmid) le_rfl) (by norm_num))

theorem annular_energy (hν : FourierCell ν) (hβ : 0 ≤ β) (hs : Summable (G β))
    (hir : InfraredMajorant β I) (hW : 0 < W) (h : ShellCuts β W m n) :
    ∫ k, spectrum (annularRow β m n) k ^ 2 ∂ν ≤ cellVolume * I * W^2 := by
  have hc := chi_pos hβ hs
  have hi := zero_le_one.trans (hir.one_le hβ)
  have hp := cellVolume_pos
  refine ((annular_chi hβ hs hir h.order).energy hν).trans ?_
  have hx := div_le_div_of_nonneg_left hi (by positivity) h.short_lower
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hp.le) hc.le).trans_eq
    (by field_simp; ring)

theorem outer_energy (hν : FourierCell ν) (hβ : 0 ≤ β) (hs : Summable (G β))
    (hir : InfraredMajorant β I) (hW : 0 < W) (h : ShellCuts β W m n) :
    ∫ k, |spectrum (outerRow β n) k| ^ 3 ∂ν ≤ cellVolume * I * chi β / W^2 := by
  have hc := chi_pos hβ hs
  have hi := zero_le_one.trans (hir.one_le hβ)
  have hp := cellVolume_pos
  refine ((outer_bound hβ hs hir n).cubic hν).trans ?_
  have hx := div_le_div_of_nonneg_left hi (by positivity) h.long_lower
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hp.le)
    (sq_nonneg _)).trans_eq (by field_simp; ring)

theorem highEnvelope_integral (hν : FourierCell ν) (hβ : 0 ≤ β) (hs : Summable (G β))
    (hir : InfraredMajorant β I) (hW : 0 < W) (h : ShellCuts β W m n) :
    ∫ k, highEnvelope β I W m n k ∂ν ≤ highCoeff I / W^2 := by
  have hc := chi_pos hβ hs
  have hi := zero_le_one.trans (hir.one_le hβ)
  have hl := lineConst_nonneg hi
  have h1 := (trunc_bound hβ hir m).integrable_power (ν := ν) 3
  have h2 := (annular_chi hβ hs hir h.order).integrable_square (ν := ν)
  have h3 := (outer_bound hβ hs hir n).integrable_power (ν := ν) 3
  have h4 := h2.const_mul (8 * lineConst I * chi β / W^4)
  unfold highEnvelope
  rw [integral_const_mul,integral_add (h1.add'' h4) h3,integral_add h1 h4,integral_const_mul]
  have ha := (core_energy hν hβ hir m).trans
    (mul_le_mul_of_nonneg_left h.short_upper (coreCoeff_nonneg hi))
  have hb := mul_le_mul_of_nonneg_left (annular_energy hν hβ hs hir hW h)
    (by positivity : 0 ≤ 8 * lineConst I * chi β / W^4)
  have he := add_le_add (add_le_add ha hb) (outer_energy hν hβ hs hir hW h)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 16/chi β)).trans_eq (by
    unfold highCoeff
    field_simp
    ring)

end
end IsingLattice.Spectral
