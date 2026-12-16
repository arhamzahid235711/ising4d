import Ising4D.formal.FrozenArm

/-!
# Deterministic pin in a gap

The pin is on the first axis at distance Y. The inner observation
may be arbitrarily modified up to m. A second annulus from Y to M
is allocated to the temperature comparison, so that the small pin
mass still multiplies both errors.
-/

namespace IsingLattice.Temperature
noncomputable section
open IsingCurrent CurrentSwitch Finset Real Filter PalmEstimate
open scoped Classical Topology

variable {m Y M : ℕ} {A ε P t s : ℝ}

theorem axis_radius (Y : ℕ) : maxRadius (axis Y) = Y := by
  apply le_antisymm
  · rw [maxRadius_le,mem_box]
    intro i
    unfold axis
    split <;> omega
  · have h := (mem_box.mp (maxRadius_le.mp (le_refl (maxRadius (axis Y))))) 0
    simp [axis] at h
    omega

theorem pin_ratio {K : ℕ} {c : ℝ} (hc : 0 < c)
    (hcrit : CoarseSpin betaC c Y) (hk : 5 ≤ K)
    (hr : (2^K)^(8*K^3+2) * max m 0 ≤ Y) (hs : Grid.Separation (2^K) Y)
    (hY : 1 ≤ Y) (hcY : gradientCost / c ≤ log Y) :
    ∀ x, maxRadius x ≤ m → G betaC (axis Y-x) ≤ 2*G betaC (axis Y) := by
  intro x hx
  have hy := (axis_radius Y).le
  have hd : 2 ≤ 2^K := le_trans (by decide : 2 ≤ 2^5)
    (Nat.pow_le_pow_right (by decide) hk)
  have hsep : (2^K)^2 * maxRadius x ≤ maxRadius (axis Y) := by
    rw [axis_radius]
    exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity)
      (by omega : 2 ≤ 8*K^3+2)) (hx.trans (le_max_left _ _))) hr
  have hη : gradientCost / c / (↑(2^K : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact hcY.trans ((log_le_log (by exact_mod_cast hY)
      (le_add_of_nonneg_left (by norm_num))).trans hs.log_le)
  have h := hcrit.ratio ⟨critical_point_bounds.1.le,le_rfl⟩ hc hy hd hs.log_le hsep hη
  apply (div_le_iff₀ (hcrit.positive hc _ hy)).mp
  linarith only [(abs_le.mp h).2]

theorem freeze_gap (hA : 0 < A) (hε : 0 < ε) (hP : 0 ≤ P) :
    ∃ J₀ : ℝ, ∀ {m Y M : ℕ} {t : ℝ}, 0 < t → t ≤ betaC/2 → Grid.Cutoff t Y →
      t*(M:ℝ)^2 ≤ 1 → 1 ≤ m → m < Y → Y < M → J₀ ≤ log Y →
      (log Y)^ε ≤ A*logGap m Y → (log M)^ε ≤ A*logGap Y M →
      Freeze (betaC-t) betaC m Y (axis Y) (Grid.logPrice m Y) (1/(log M)^P) := by
  obtain ⟨c,hc,hcrit,hnear⟩ := dp_lattice.coarse dpStart_pos dpConstant_pos Sliding.infrared
  obtain ⟨J₀,hJ⟩ := Grid.admissible_gap hA hε hc (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨J₁,hK⟩ := Grid.fit hA hε (le_refl (16:ℝ)) 0 0
  obtain ⟨J₂,hT⟩ := certified_gap hA hε hP
  refine ⟨max (max J₀ J₁) (max J₂ (gradientCost/c)),?_⟩
  intro m Y M t ht hβ hcut htM hm hmY hYM hJY hg hg'
  simp only [max_le_iff] at hJY
  have hY := hm.trans hmY.le
  have hM : (1:ℝ) < M := by exact_mod_cast (lt_of_le_of_lt hY hYM)
  have hp : 0 < log M := log_pos hM
  have hl := log_le_log (by exact_mod_cast hY : (0:ℝ) < Y) (Nat.cast_le.mpr hYM.le)
  have hs := hnear t ht hβ Y hcut
  have h₀ : 0 ≤ betaC-t := by linarith only [ht,hβ]
  obtain ⟨_,hk,_,hr,hD,_,_⟩ := hK hm hmY hJY.1.2 hg
  have hu : Grid.Admissible (betaC-t) 0 Y c 1 (fixedWeight (betaC-t) 0 (axis Y)) := by
    right
    left
    refine ⟨axis Y, by rw [sub_zero,axis_radius],?_,rfl⟩
    rw [sub_zero,rpow_one]
    exact hs _ (axis_radius Y).le
  exact ⟨h₀,sub_le_self _ ht.le,summable_of_lt_betaC h₀ (sub_lt_self _ ht),hmY.le,
    (axis_radius Y).le,hs.positive hc _ (axis_radius Y).le,
    pin_ratio hc (hcrit Y) hk hr hD hY hJY.2.2,
    hJ 0 _ ht hβ hcut hm hmY hJY.1.1 hg hu,
    hT ht.le (by linarith only [ht,hβ]) htM hY hYM (hJY.2.1.trans hl) hg',
    (exp_pos _).le,by positivity⟩

theorem cutoff_antitone (h : Grid.Cutoff t Y) (hst : s ≤ t) : Grid.Cutoff s Y := by
  have hc := Grid.criticalIR_pos
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hst (by positivity)) h

theorem star_agreement (hA : 0 < A) (hε : 0 < ε) (hP : 0 ≤ P) :
    ∃ J₀ : ℝ, ∀ {m Y M : ℕ} {t s : ℝ}, 0 < s → s ≤ t → t ≤ betaC/2 → Grid.Cutoff t Y →
      t*(M:ℝ)^2 ≤ 1 → 1 ≤ m → m < Y → Y < M → J₀ ≤ log Y →
      (log Y)^ε ≤ A*logGap m Y → (log M)^ε ≤ A*logGap Y M →
      Agreement (betaC-t) (betaC-s) m (2*Grid.logPrice m Y + 8*(1/(log M)^P)) := by
  obtain ⟨J₀,hJ⟩ := freeze_gap hA hε hP
  refine ⟨J₀,?_⟩
  intro m Y M t s hs hst ht hcut hM hm hY hYM hj hg hg'
  exact (hJ (hs.trans_le hst) ht hcut hM hm hY hYM hj hg hg').agree
    (hJ hs (hst.trans ht) (cutoff_antitone hcut hst)
      ((mul_le_mul_of_nonneg_right hst (sq_nonneg _)).trans hM) hm hY hYM hj hg hg')

end
end IsingLattice.Temperature
