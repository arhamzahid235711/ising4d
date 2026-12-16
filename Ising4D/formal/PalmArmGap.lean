import Ising4D.formal.PalmMix

/-!
# The stretched exponential arm bound suffices

The only geometric comparison used here has root zero and an
ordinary weighted terminal. The one-arm logarithmic gap has the
same exponent ε as the intended transform rate loss.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

open Cylinder

variable {H B p c M J : ℝ}

def ExpArm (hβ : 0 ≤ β) (hG : Summable (G β)) (H B ε K c : ℝ) (U : ℕ) : Prop :=
  ∀ ⦃l N : ℕ⦄, 2 ≤ l → l < N → N ≤ U → B ≤ log N →
    (log N)^ε ≤ 5*gapCost K*logGap l N →
    ∀ᶠ S : Finset Site in atTop, ExteriorTV hβ hG S l N
      (H*exp (-(c*(logGap l N)^((1:ℝ)/4))))

def armCost (K c : ℝ) := (5*gapCost K)^((1:ℝ)/4)/(10*c)

theorem armCost_pos (hk : 0 ≤ K) (hc : 0 < c) : 0 < armCost K c := by
  have hp := gapCost_pos hk
  unfold armCost
  positivity

theorem arm_polynomial {D : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hε : 0 < ε)
    (hJ : 0 < J) (hD : 0 ≤ D) (hg : J^ε ≤ 5*gapCost K*D)
    (ht : 20*(0+(4/ε+1))*armCost K c/(ε/4) ≤ J^(ε/4/2)) :
    exp (-(c*D^((1:ℝ)/4))) ≤ 1/J^(4/ε+1) := by
  have hk := gapCost_pos hK
  have h₁ : J^(ε/4) ≤ armCost K c * (10*(c*D^((1:ℝ)/4))) := by
    rw [show ε/4 = ε*((1:ℝ)/4) by ring,rpow_mul hJ.le]
    refine (rpow_le_rpow (by positivity) hg (by norm_num : 0 ≤ (1:ℝ)/4)).trans ?_
    rw [mul_rpow (by positivity) hD,armCost]
    exact le_of_eq (by field_simp; ring)
  have h₂ := gap_exponential hJ (armCost_pos hK hc) (show 0 < ε/4 by positivity)
    (show (0:ℝ) ≤ 0 by norm_num) (show 0 ≤ 4/ε+1 by positivity) h₁ ht
  rw [rpow_zero,one_mul,mul_div_cancel_left₀ _ (by norm_num : (10:ℝ) ≠ 0)] at h₂
  exact h₂

theorem arm_uniform (B : ℝ) (hH : 0 ≤ H) (hK : 0 ≤ K) (hc : 0 < c) (hε : 0 < ε) :
    ∃ M : ℝ, B ≤ M ∧ ∀ ⦃β : ℝ⦄ ⦃U : ℕ⦄ (hβ : 0 ≤ β) (hG : Summable (G β)),
      ExpArm hβ hG H B ε K c U → OneArm hβ hG H M ε K U := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_power (show 0 < ε/4/2 by positivity)
    (20*(0+(4/ε+1))*armCost K c/(ε/4)))
  refine ⟨max B T,le_max_left _ _,?_⟩
  intro β U hβ hG he l N hl hn hu hm hg
  have hp := log_pos (show (1:ℝ)<N by exact_mod_cast show 1 < N by omega)
  have hD : 0 ≤ logGap l N :=
    le_min (sub_nonneg.mpr (log_le_log (show (0:ℝ)<l by exact_mod_cast show 0 < l by omega)
      (Nat.cast_le.mpr hn.le))) (by positivity)
  have ht := arm_polynomial hK hc hε hp hD hg (hT _ ((le_max_right _ _).trans hm))
  refine (he hl hn hu ((le_max_left _ _).trans hm) hg).mono ?_
  intro S hs f hf
  refine (hs f hf).trans ?_
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht hH

theorem Detectors.threshold (h : Detectors β H p B U) (hb : B ≤ M) :
    Detectors β H p M U :=
  ⟨h.1,fun _ _ _ hm hM => h.2 hm (hb.trans hM)⟩

/-- Input list for one lattice point in the family. All hypotheses are
on ordinary spin quantities or the actual infinite weighted currents. -/
def LocalInputs (β A C H p B ε c : ℝ) (U : ℕ) : Prop :=
  ∃ (hβ : 0 ≤ β) (hG : Summable (G β)),
    InfraredMajorant β A ∧ Slide β C ∧ (U:ℝ)^2 ≤ H*chi β ∧ Detectors β H p B U ∧
    ExpArm hβ hG H B ε (growthCost A C) c U

theorem local_to_inputs (A B : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H) (hp : 0 ≤ p)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ ⦃β U⦄, LocalInputs β A C H p B ε c U → Inputs β A C M ε U := by
  have hk : 0 ≤ growthCost A C := by linarith only [(growthCost_bounds A C).1]
  obtain ⟨B',hB,hT⟩ := arm_uniform B hH hk hc hε
  obtain ⟨M,hM⟩ := geometry_uniform B' hH hp hε hk
  refine ⟨M,?_⟩
  rintro β U ⟨hβ,hG,hA,hs,ht,hd,he⟩
  exact ⟨hβ,hG,hA,hC,hs,hM hβ hG ht (hd.threshold hB) (hT hβ hG he)⟩

end
end IsingLattice.PalmEstimate
