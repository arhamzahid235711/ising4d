import Ising4D.formal.PalmGap

/-!
# Quantitative long-scale estimates for the Palm mesh

The large-parameter requirements below are all monotone in the
reference mean. They hold eventually for every fixed exponent in
(0,1). The geometric comparison is only ever used at that exponent.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

variable {M b p : ℝ}

theorem eventually_power (hp : 0 < p) (b : ℝ) : ∀ᶠ x : ℝ in atTop, b ≤ x^p := by
  let z := max 1 b
  have hz : 0 < z := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (z^(1/p))] with x hx
  have h := rpow_le_rpow (rpow_pos_of_pos hz (1/p)).le hx hp.le
  rw [← rpow_mul hz.le,div_mul_cancel₀ _ hp.ne',rpow_one] at h
  exact (le_max_right _ _).trans h

def Ample (A K M ε a : ℝ) : Prop :=
  1 ≤ a ∧ 8000*A^2 ≤ a ∧ 4*K ≤ a^ε ∧ gapCost K*M ≤ a^ε ∧
  4*gapCost K/ε ≤ a^(ε/2) ∧ 2 ≤ a^(1-ε)

theorem Ample.eventually (A K M : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ a in atTop, Ample A K M ε a := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (8000*A^2),
    eventually_power hε (4*K),eventually_power hε (gapCost K*M),
    eventually_power (show 0 < ε/2 by positivity) (4*gapCost K/ε),
    eventually_power (sub_pos.mpr hε') 2] with a h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem Ample.mono (h : Ample A K M ε a) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hb : a ≤ b) : Ample A K M ε b := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have ha := zero_le_one.trans h₁
  have hu := rpow_le_rpow ha hb hε
  exact ⟨h₁.trans hb,h₂.trans hb,h₃.trans hu,h₄.trans hu,
    h₅.trans (rpow_le_rpow ha hb (by positivity)),
    h₆.trans (rpow_le_rpow ha hb (sub_nonneg.mpr hε'))⟩

theorem Ample.ratio (h : Ample A K M ε a) (hK : 0 ≤ K) (hε : 0 < ε)
    (hL : 2 ≤ L) (hr : 2*L ≤ r) (hg : a^ε ≤ gapCost K*logGap L r) :
    a^2*L ≤ (r : ℝ) := by
  have ha := zero_lt_one.trans_le h.1
  have hk := gapCost_pos hK
  have hp := log_le_rpow_div ha.le (half_pos hε)
  have hx : gapCost K*(2*log a) ≤ a^ε := by
    calc
      _ ≤ gapCost K * (2*(a^(ε/2)/(ε/2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num)) hk.le
      _ = (4*gapCost K/ε)*a^(ε/2) := by ring
      _ ≤ a^(ε/2)*a^(ε/2) := mul_le_mul_of_nonneg_right h.2.2.2.2.1 (by positivity)
      _ = _ := by rw [← rpow_add ha,add_halves]
  have hs := ((mul_le_mul_left hk).mp (hx.trans hg)).trans (min_le_left _ _)
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast show 0 < L by omega
  have h₁ : 0 < (r:ℝ) := by exact_mod_cast show 0 < r by omega
  refine (log_le_log_iff (by positivity) h₁).mp ?_
  rw [log_mul (by positivity) h₀.ne',log_pow]
  push_cast
  exact le_sub_iff_add_le.mp hs

theorem Ample.strip (h : Ample A K M ε a) (hK : 0 ≤ K) (hε : 0 < ε)
    (hβ : 0 ≤ β) (hG : Summable (G β)) (hA : InfraredMajorant β A)
    (hL : 2 ≤ L) (hr : 2*L ≤ r) (hu : r+L ≤ U) (hd : 1 ≤ d)
    (hg : a^ε ≤ gapCost K*logGap L r) :
    weightSum β (bandStrip L r U) ≤ a*(d/a)^2 := by
  have ha := zero_lt_one.trans_le h.1
  have hr' : 0 < (r:ℝ) := by exact_mod_cast show 0 < r by omega
  refine (strip_weight hβ hG (show 0 < r by omega) (by omega) hu A ?_).trans ?_
  · intro n hn p hp
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact hA.outside hβ hp
  calc
    _ ≤ a*L/r := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.2.1 (Nat.cast_nonneg L)) hr'.le
    _ ≤ 1/a := by
      rw [div_le_div_iff₀ hr' ha]
      linarith only [h.ratio hK hε hL hr hg]
    _ = a*(1/a)^2 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hd ha.le) 2) ha.le

/-- The actual integer width choice. The factor two comes from flooring. -/
theorem Ample.width (h : Ample A K M ε a) :
    ∃ n : ℕ, n+2 = ⌊a^(1-ε)⌋₊ ∧ ∃ d : ℝ, ((n:ℝ)+2)*d = a ∧ a^ε ≤ d ∧
      d ≤ a ∧ d/a ≤ 2*a^(-1+ε) := by
  have ha := zero_lt_one.trans_le h.1
  have ht := h.2.2.2.2.2
  have hf := Nat.floor_le (show 0 ≤ a^(1-ε) by positivity)
  have hu := Nat.lt_floor_add_one (a^(1-ε))
  obtain ⟨n,hn⟩ : ∃ n : ℕ, n+2 = ⌊a^(1-ε)⌋₊ := by
    have h₂ : 2 ≤ ⌊a^(1-ε)⌋₊ := by
      by_contra! hg
      have : ((⌊a^(1-ε)⌋₊:ℕ):ℝ) ≤ 1 := by exact_mod_cast show ⌊a^(1-ε)⌋₊ ≤ 1 by omega
      linarith only [this,ht,hu]
    exact ⟨_,Nat.sub_add_cancel h₂⟩
  rw [← hn] at hf hu
  push_cast at hf hu
  let N := (n:ℝ)+2
  have hp : 0 < N := by unfold N; positivity
  refine ⟨n,hn,a/N,mul_div_cancel₀ _ hp.ne',?_,?_,?_⟩
  · apply (le_div_iff₀ hp).mpr
    refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ a^ε)).trans ?_
    rw [← rpow_add ha,add_sub_cancel, rpow_one]
  · exact div_le_self ha.le (by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) n])
  · have hz : a^(1-ε) ≤ 2*N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [show a/N/a = 1/N by field_simp; ring,show -1+ε = -(1-ε) by ring,rpow_neg ha.le,
      ← div_eq_mul_inv]
    exact (div_le_div_iff₀ hp (by positivity)).mpr (by simpa using hz)

end
end IsingLattice.PalmEstimate
