import Ising4D.formal.PalmDecay
import Ising4D.formal.PalmExterior

/-!
# Joint count comparison from one weighted arm and two detectors

These hypotheses are all for the full, undepleted lattice. There
is no change of terminal, tilted endpoint or exterior coupling.
The arm estimate is genuinely joint. The detector estimates charge
one probability per pair of arms for *any* wrong membership.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

open Cylinder

variable {H p B M : ℝ}

/-- Upper bounds for the two probabilities in the full weighted pair.
The near term includes the mass of terminals within four detector radii.
The far term is a connection in the complement of the full root cluster. -/
def Detectors (β H p B : ℝ) (U : ℕ) : Prop :=
  let μ := (starCurrent β 0).prod (starCurrent β 0)
  (∀ ⦃L l : ℕ⦄, 2 ≤ L → L < l → l ≤ U →
    μ (globalMiss (box L) (box l)) ≤
      ENNReal.ofReal (H*(log l)^p*((L:ℝ)/l)^((1:ℝ)/2) + H*(l:ℝ)^2/chi β)) ∧
  (∀ ⦃m r z : ℕ⦄, 0 < m → B ≤ log m → 32*m ≤ r → r ≤ z → z ≤ U →
    μ (globalExtra (box m) (radialBand r z)) ≤ ENNReal.ofReal
      (H*(log r)^p*((m:ℝ)/r)^2))

/-- One fixed power in the paper's joint comparison for weighted arms.
The finite window is an observation of the infinite current, with the
terminal included in the sampling space and integrated out of the test. -/
def OneArm (hβ : 0 ≤ β) (hG : Summable (G β)) (H B ε K : ℝ) (U : ℕ) : Prop :=
  ∀ ⦃l N : ℕ⦄, 2 ≤ l → l < N → N ≤ U → B ≤ log N →
    (log N)^ε ≤ 5*gapCost K*logGap l N →
    ∀ᶠ S : Finset Site in atTop, ExteriorTV hβ hG S l N (H/(log N)^(4/ε+1))

def Enough (H p B ε K J : ℝ) : Prop :=
  1 ≤ J ∧ 2*B ≤ J ∧ 40*gapCost K ≤ J^ε ∧
    20*(p+(4/ε+1))*gapCost K/ε ≤ J^(ε/2) ∧
    comparisonCost H (4/ε+1)*(gapCost K)^(4/ε) ≤ J

theorem Enough.eventually (H p B K : ℝ) (hε : 0 < ε) :
    ∀ᶠ J in atTop, Enough H p B ε K J := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*B),
    eventually_power hε (40*gapCost K),
    eventually_power (half_pos hε) (20*(p+(4/ε+1))*gapCost K/ε),
    eventually_ge_atTop (comparisonCost H (4/ε+1)*(gapCost K)^(4/ε))]
    with J h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem geometry_power (hβ : 0 ≤ β) (hG : Summable (G β)) (hH : 0 ≤ H)
    (hp : 0 ≤ p) (hε : 0 < ε) (hK : 0 ≤ K)
    (ht : (U:ℝ)^2 ≤ H*chi β) (hd : Detectors β H p B U)
    (ha : OneArm hβ hG H B ε K U)
    (hM : ∀ J ≥ M, Enough H p B ε K J) :
    PowerMix β ε K M U := by
  intro L r z hL hr hz hu hJ hg
  have hk := gapCost_pos hK
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hM _ hJ
  have hj := zero_lt_one.trans_le h₁
  have hD : 40 ≤ logGap L r := (mul_le_mul_left hk).mp (by
    rw [mul_comm]; exact h₃.trans hg)
  have hD' : 0 ≤ logGap L r := by linarith
  obtain ⟨l,N,hl,hn,hz',h₆,h₇,h₈,h₉⟩ := detector_scales hL hr hD
  have hN : 0 < (N:ℝ) := by exact_mod_cast show 0 < N by omega
  have hN' := log_le_log hN (Nat.cast_le.mpr (show N ≤ r by omega))
  have hNm := log_le_log hN (Nat.cast_le.mpr (show N ≤ 2*N by omega))
  have hn' : 0 < log N := by linarith only [h₆,hj]
  have hB : B ≤ log N := by linarith only [h₂,h₆]
  have hgap : (log N)^ε ≤ 5*gapCost K*logGap l N := by
    refine ((rpow_le_rpow hn'.le hN' hε.le).trans hg).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₇ hk.le]
  have harm := ha (show 2 ≤ l by omega) hn (by omega) hB hgap
  have hq : 0 ≤ 4/ε+1 := by positivity
  have hs := gap_exponential hj hk hε hp hq hg h₄
  have hs' : logGap L r/2 ≤ log r - log l := by
    have hll := log_le_log (show (0:ℝ)<l by exact_mod_cast show 0 < l by omega)
      (Nat.cast_le.mpr hn.le)
    push_cast at hNm
    linarith only [hll,hNm,h₉]
  have hnear := decay_near hL hl (by omega) (hz.trans hu) hD' h₁ h₈ hs'
    (chi_pos hβ hG) ht hH hp hs
  have hfar := decay_far (show 0 < 2*N by omega) (show 0 < r by omega)
    hD' (by push_cast; exact h₉) hH hs
  have hin := (hd.1 hL hl (by omega)).trans (ENNReal.ofReal_le_ofReal hnear)
  have hout := (hd.2 (show 0 < 2*N by omega) (hB.trans hNm) hz' hz hu).trans
    (ENNReal.ofReal_le_ofReal hfar)
  have hm := countTV_global hβ hG L l (2*N) r z (by positivity : 0 ≤ (H+H^2)/(log r)^(4/ε+1))
    (by positivity : 0 ≤ H/(log r)^(4/ε+1))
    (harm.mono (fun _ h => h.detectors hβ hG (by omega))) hin hout
  refine hm.weaken (le_trans ?_ (decay_total hj hk h₅))
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (decay_arm hH hq hj h₆) (by norm_num)) _

/-- The lower threshold is uniform in temperature, volume and all
three observation cutoffs. -/
theorem geometry_uniform (B : ℝ) (hH : 0 ≤ H) (hp : 0 ≤ p)
    (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ M : ℝ, ∀ ⦃β : ℝ⦄ ⦃U : ℕ⦄ (hβ : 0 ≤ β) (hG : Summable (G β)),
      (U:ℝ)^2 ≤ H*chi β → Detectors β H p B U → OneArm hβ hG H B ε K U →
      PowerMix β ε K M U := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Enough.eventually H p B K hε)
  exact ⟨M,fun _ _ hβ hG ht hd ha => geometry_power hβ hG hH hp hε hK ht hd ha hM⟩

end
end IsingLattice.PalmEstimate
