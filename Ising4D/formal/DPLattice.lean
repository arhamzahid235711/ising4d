import Ising4D.formal.DPSlices
import Ising4D.formal.SlidingInfrared
import Ising4D.formal.MMS

/-!
# The four-dimensional sharp-scale lower inequality on the free lattice

This instance of the Duminil-Copin--Panis bound uses no unproved
spin estimates. A reflected exit bound supplies the lower inequality,
and the real-space infrared estimate makes all eight dry probabilities
at least one half with the same temperature-independent cutoff.
-/

namespace IsingLattice
open Finset Real PalmEstimate FoldCut
noncomputable section

def dpStart : ℕ := max 1 ⌈2*pointCost Sliding.constant⌉₊
def dpConstant : ℝ := 1 / 2799360

theorem dpStart_pos : 1 ≤ dpStart := le_max_left _ _
theorem dpConstant_pos : 0 < dpConstant := by unfold dpConstant; norm_num

theorem FoldCut.face_half {β : ℝ} (hβ : 0 ≤ β) (hc : β ≤ betaC)
    {n : ℕ} (hn : dpStart ≤ n) (d : Face) :
    G β ((face (4*n) d).reflect 0) ≤ 1/2 := by
  have h₁ : 2*pointCost Sliding.constant ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  let x := (face (4*n) d).reflect 0
  have h₂ : n ≤ maxRadius x := by
    have h := reflect_radius d (4*n) 0
    simp only [coord,view,flipAxis_zero,ite_self,Pi.zero_apply,sub_zero] at h
    unfold x
    omega
  have h₃ : (n:ℝ) ≤ (1+(maxRadius x:ℝ))^2 := by
    have h : (n:ℝ) ≤ maxRadius x := by exact_mod_cast h₂
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  change G β x * 2 ≤ _
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+(maxRadius x:ℝ))^2)
  linarith only [h₁,h₃,Sliding.infrared_at hβ hc x]

/-- Even when the first contracting set has diameter exactly 8n,
its existence has no effect on this estimate. -/
theorem dp_lower {β : ℝ} (hβ : 0 ≤ β) (hc : β ≤ betaC) {n : ℕ}
    (hn : dpStart ≤ n) (hsharp : ¬ AtSharpScale β (4*n-1)) :
    dpConstant ≤ β * G β (axis n) * dpDen β n := by
  have hn' := dpStart_pos.trans hn
  have hk : 1 ≤ 4*n := by omega
  have he := all_faces (k := 4*n) (by omega) hβ hsharp (face (4*n)) (face_separates _)
    (face_inside _) (face_zero hk) (face_half hβ hc hn) (face_cover _)
  have hp := sum_le_sum (s := (univ : Finset Face)) fun d _ =>
    mul_le_mul_of_nonneg_left (price_bound hβ hn' d) (by norm_num : (0:ℝ) ≤ 2)
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card Face = 8 by simp [Face]] at hp
  unfold dpConstant
  push_cast at hp
  linarith only [he,mul_le_mul_of_nonneg_left hp hβ]

/-- The exact DP13 premise used by the lattice estimates. -/
theorem dp_lattice : DP13 dpStart dpConstant := by
  intro β hc n hn hsharp
  exact dp_lower ((half_pos critical_point_bounds.1).le.trans hc.1) hc.2 hn
    (fun h => hsharp (h.mono (by omega)))

theorem sharp_envelope_lattice :
    ∃ C : ℝ, SharpEnvelope betaC C 2 (log 2) :=
  dp_lattice.envelope_of_ir dpStart_pos dpConstant_pos Sliding.infrared

theorem sharp_axial_lattice :
    SharpAxial dpStart (dpConstant / (1283*betaC)) :=
  dp_lattice.axial dpStart_pos near_upper

theorem lattice_loglog {β : ℝ} {k : ℕ} (hc : β ∈ Set.Icc (betaC/2) betaC)
    (hk : 3 ≤ k) (hsharp : ¬ AtSharpScale β (4*k)) :
    log (log k) ≤ logBubbleConstant
        (hardyConstant (dpConstant / (1283*betaC)) (initialAxis dpStart)) * bubble (G β) k :=
  spin_loglog near_axial
    (div_pos dpConstant_pos (mul_pos (by norm_num) critical_point_bounds.1))
    sharp_axial_lattice hc hk hsharp

theorem critical_loglog {k : ℕ} (hk : 3 ≤ k) :
    log (log k) ≤ logBubbleConstant
        (hardyConstant (dpConstant / (1283*betaC)) (initialAxis dpStart)) * bubble (G betaC) k :=
  lattice_loglog ⟨by linarith only [critical_point_bounds.1],le_rfl⟩ hk (critical_no_exit _)

end
end IsingLattice
