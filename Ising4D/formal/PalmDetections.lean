import Ising4D.formal.PalmExtra
import Ising4D.formal.PalmRate

/-!
# Uniform detector budgets for the marked Laplace proof

Both estimates concern events in the actual infinite product. A
single choice of constants works for every summable temperature
between zero and criticality, at every cutoff.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}

open Cylinder

variable {H p : ℝ} {m M N : ℕ}

theorem detector_logs (hm : 2 ≤ M) :
    crossingLog M ^ 2 ≤ 2^16 * (log M)^((16:ℕ):ℝ) := by
  have hp : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hq : (M:ℝ)+2 ≤ (M:ℝ)^2 := by nlinarith
  have hl := log_le_log (by positivity) hq
  rw [log_pow,Nat.cast_ofNat] at hl
  rw [rpow_natCast,← mul_pow]
  unfold crossingLog
  rw [← pow_mul]
  exact pow_le_pow_left₀ (log_nonneg (by linarith)) hl 16

theorem path_profile_upper (hK : 0 ≤ K) (hH : K*2^16 ≤ H) (hl : 2 ≤ N) :
    K * pathProfile L N ≤ H * (log N)^((16:ℕ):ℝ) * ((L:ℝ)/N)^((1:ℝ)/2) := by
  rw [pathProfile,sqrt_eq_rpow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (detector_logs hl) hK).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right hH
  rw [rpow_natCast]
  positivity

theorem gap_profile_upper (hB : 0 ≤ p) (hI : 0 ≤ A)
    (hH : neutralFactor p A*2^16 ≤ H) (hm : m ≤ M) (hM : 2 ≤ M) :
    gapError p A m M ≤ H * (log M)^((16:ℕ):ℝ) * ((m:ℝ)/M)^2 := by
  have hf := neutralFactor_nonneg hB hI
  have hu := (mul_le_mul_of_nonneg_right (crossingLog_mono hm) (crossingLog_pos M).le).trans
    ((sq _).symm.le.trans (detector_logs hM))
  have he := mul_le_mul_of_nonneg_left hu hf
  rw [← mul_assoc (neutralFactor p A) (2^16)] at he
  have hg : 0 ≤ (log M)^((16:ℕ):ℝ) := by rw [rpow_natCast]; positivity
  have hx := he.trans (mul_le_mul_of_nonneg_right hH hg)
  apply le_trans (le_of_eq _) (mul_le_mul_of_nonneg_right hx (sq_nonneg ((m:ℝ)/M)))
  unfold gapError
  rw [div_pow]
  ring

theorem detectors_of_profiles {K θ I p : ℝ} {m₀ : ℕ} {J : ℝ}
    (hβ : 0 ≤ β) (hs : Summable (G β)) (ht : β ≤ θ)
    (hK : 0 ≤ K) (hP : ∀ L l : ℕ, 0 < L → L ≤ l → PathScales θ p I K L l)
    (hQ : ∀ m M : ℕ, m₀ ≤ m → 32*m ≤ M → GapScale θ p I m M)
    (hH : K*2^16 ≤ H) (hH' : neutralFactor p I*2^16 ≤ H)
    (hJ : log (m₀+1:ℝ) ≤ J) (U : ℕ) :
    Detectors β H ((16:ℕ):ℝ) J U := by
  constructor
  · intro L l hL hl _
    apply le_trans (PathScales_miss (hP L l (by omega) hl.le) hl.le hβ hs ht)
    apply ENNReal.ofReal_le_ofReal
    apply (path_profile_upper (L := L) hK hH (show 2 ≤ l by omega)).trans
    have hhn := (mul_nonneg hK (show (0:ℝ) ≤ 2^16 by norm_num)).trans hH
    exact le_add_of_nonneg_right (div_nonneg (by positivity) (chi_pos hβ hs).le)
  · intro m M z hm hj hg _ _
    have h₀ : m₀ ≤ m := by
      have hm' : (0:ℝ) < m := by exact_mod_cast hm
      have hlt := (log_le_log_iff (by positivity) hm').mp (hJ.trans hj)
      exact_mod_cast (show (m₀:ℝ) ≤ m by linarith)
    have g := hQ m M h₀ hg
    have hr (x : Site) (hx : x ∈ radialBand M z) : M ≤ maxRadius x :=
      (lt_of_not_ge fun h => (mem_sdiff.mp hx).2 (maxRadius_le.mp h)).le
    apply le_trans (GapScale_extra g hβ hs ht hr)
    exact ENNReal.ofReal_le_ofReal
      (gap_profile_upper g.tail_nonneg g.ir_nonneg hH' g.lt.le (by omega))

theorem detectors_uniform {n₀ : ℕ} {b : ℝ} (hd : DP13 n₀ b) (h₀ : 1 ≤ n₀) (hb : 0 < b) :
    ∃ H₀ J₀ : ℝ, ∀ H J : ℝ, H₀ ≤ H → J₀ ≤ J →
      ∀ ⦃β : ℝ⦄, 0 ≤ β → Summable (G β) → β ≤ betaC →
      ∀ U : ℕ, Detectors β H ((16:ℕ):ℝ) J U := by
  obtain ⟨A,hA⟩ := hd.envelope_of_ir h₀ hb Sliding.infrared
  obtain ⟨K,hK,hP⟩ := uniform_pathScales hA irCost_pos.le Sliding.infrared
  obtain ⟨m₀,hQ⟩ := uniform_gapScale hA Sliding.infrared irCost_pos.le
  refine ⟨max (K*2^16) (neutralFactor 2 irCost*2^16),log (m₀+1:ℝ),?_⟩
  intro H J hH hJ β hβ hs ht U
  exact detectors_of_profiles hβ hs ht hK.le hP hQ (le_trans (le_max_left _ _) hH)
    (le_trans (le_max_right _ _) hH) hJ U


end
end IsingLattice.PalmEstimate
