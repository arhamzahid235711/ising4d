import Ising4D.formal.PalmClock

/-!
# The power gap from successive mean thresholds

The proof uses absolute growth when the next log radius is smaller
than the reference mean. Beyond that range relative growth is
essential. Neither bound is deduced from the predicted logarithmic
bubble equivalent.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

def logGap (L r : ℕ) := min (log r - log L) (log r/2)

def gapCost (K : ℝ) := 2 + 8*K

theorem gapCost_pos (hK : 0 ≤ K) : 0 < gapCost K := by unfold gapCost; positivity

theorem gap_limits (hL : 2 ≤ L) (hr : 2*L ≤ r) :
    0 ≤ log L ∧ 0 ≤ logGap L r ∧ logGap L r ≤ log r ∧
    log r - log L ≤ 2*logGap L r := by
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast show 1 ≤ L by omega
  have h₂ := log_nonneg h₁
  have h₃ := log_le_log (zero_lt_one.trans_le h₁)
    (Nat.cast_le.mpr (show L ≤ r by omega))
  unfold logGap
  rcases le_total (log r - log L) (log r/2) with h|h
  · rw [min_eq_left h]
    exact ⟨h₂,by linarith,by linarith,by linarith⟩
  · rw [min_eq_right h]
    exact ⟨h₂,by linarith,by linarith,by linarith⟩

private theorem power_split {x D : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hl : a^ε ≤ D) (hr : a^ε*x ≤ a*D) :
    x^ε ≤ D := by
  rcases le_or_gt x a with hu|hu
  · exact (rpow_le_rpow hx hu hε).trans hl
  · have hu' := ha.trans hu
    have h₁ := rpow_le_rpow ha.le hu.le (sub_nonneg.mpr hε')
    rw [rpow_sub ha,rpow_sub hu',rpow_one,rpow_one] at h₁
    have h₂ := (div_le_div_iff₀ (rpow_pos_of_pos ha ε) (rpow_pos_of_pos hu' ε)).mp h₁
    apply (mul_le_mul_left ha).mp
    linarith only [h₂,hr]

/-- The same lower bound serves both the fine mesh (a the full clock)
and the lower-tail ladder (a the current level, with d=a). -/
theorem power_gap (h : Growth β K) (ha : 0 < a) (hd : a^ε ≤ d) (hda : d ≤ a)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hL : 2 ≤ L) (hr : 2*L ≤ r)
    (hl : mass β L ≤ 2*a) (hj : d/2 ≤ mass β r - mass β L) :
    a^ε ≤ gapCost K * logGap L r ∧ (log r)^ε ≤ gapCost K * logGap L r := by
  obtain ⟨hn,hp,hu,hg⟩ := gap_limits hL hr
  have hk : 0 ≤ K := by linarith only [h.1]
  have hd' : 0 < d := (rpow_pos_of_pos ha ε).trans_le hd
  obtain ⟨h₁,h₂⟩ := h.2.2 hL hr
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left hg hk)
  have h₄ : K*(logGap L r) ≥ 0 := mul_nonneg hk hp
  have h₅ : a^ε ≤ gapCost K*logGap L r := by
    unfold gapCost
    linarith only [hd,hj,h₃,h₄,hp]
  have h₆ : K*mass β L*(log r - log L) ≤ K*(2*a)*(2*logGap L r) := by
    refine (mul_le_mul_of_nonneg_left hg
      (mul_nonneg hk (show 0 ≤ mass β L from weightSum_nonneg _ _))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hk) (by positivity)
  refine ⟨h₅,power_split ha (hp.trans hu) hε hε' h₅ ?_⟩
  have h₇ := (mul_le_mul_of_nonneg_right hj hn).trans (h₂.trans h₆)
  have h₈ := (mul_le_mul_of_nonneg_left hg hd'.le).trans
    (mul_le_mul_of_nonneg_right hda (by positivity))
  unfold gapCost
  linarith only [h₇,h₈,mul_le_mul_of_nonneg_right hd (hp.trans hu)]

/-- A fixed polynomial comparison suffices. All inner radii in this
definition are at least two and all outer observations are finite. -/
def PowerMix (β ε K M : ℝ) (U : ℕ) : Prop :=
  ∀ ⦃L r z : ℕ⦄, 2 ≤ L → 2*L ≤ r → r ≤ z → z ≤ U →
    M ≤ log r → (log r)^ε ≤ gapCost K * logGap L r →
    CountTV β L r z (1/(gapCost K * log r)^(4/ε))

theorem PowerMix.restrict {M : ℝ} {V : ℕ} (h : PowerMix β ε K M U) (hv : V ≤ U) :
    PowerMix β ε K M V :=
  fun _ _ _ h₁ h₂ h₃ h₄ => h h₁ h₂ h₃ (h₄.trans hv)

theorem PowerMix.step {M : ℝ} {z : ℕ} (hm : PowerMix β ε K M U)
    (h : Growth β K) (ha : 0 < a) (hd : a^ε ≤ d) (hda : d ≤ a)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hL : 2 ≤ L) (hr : 2*L ≤ r)
    (hl : mass β L ≤ 2*a) (hj : d/2 ≤ mass β r - mass β L)
    (hM : gapCost K * M ≤ a^ε) (hz : r ≤ z) (hz' : z ≤ U) :
    CountTV β L r z (1/a^4) := by
  obtain ⟨h₁,h₂⟩ := power_gap h ha hd hda hε.le hε' hL hr hl hj
  have hk := gapCost_pos (show 0 ≤ K by linarith only [h.1])
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (gap_limits hL hr).2.2.1 hk.le)
  have h₄ := (mul_le_mul_left hk).mp (hM.trans h₃)
  refine (hm hL hr hz hz' h₄ h₂).weaken (one_div_le_one_div_of_le (by positivity) ?_)
  have ht := rpow_le_rpow (rpow_pos_of_pos ha ε).le h₃ (show 0 ≤ 4/ε by positivity)
  rw [← rpow_mul ha.le, mul_div_cancel₀ _ hε.ne',show (4:ℝ) = ↑(4:ℕ) by norm_num,
    rpow_natCast] at ht
  exact ht

end
end IsingLattice.PalmEstimate
