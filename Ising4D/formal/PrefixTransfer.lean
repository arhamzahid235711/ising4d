import Ising4D.formal.PrefixLaw

/-!
# Restoring the strengths of all earlier supplements

Work at the original denominator. The partition ratio r is the
retained fraction in the projection inequality. A product of i
survival factors loses r^i pointwise. Including the source current
costs exactly one more factor, irrespective of the terminal mask.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (J D : E → ℝ) (I : E → Prop) (d : V → ℕ)
variable {T α : ℝ}

/-- Apply the one-sided projection inequality both to the scaled
marker and to its complement. -/
theorem marker_retained (b : MarkerBand V) (n : Counts E)
    (hD : ∀ e, 0 ≤ D e) (hd : D ≤ J) (hi : ∀ e, I e → D e = J e)
    (hI : ∀ e, b.visible G d e → I e) (hw : b.Positive)
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1) :
    partition_ratio G J D I * (α * markerMean G D d b T n) ≤ α * markerMean G J d b T n ∧
    partition_ratio G J D I * (1 - α * markerMean G D d b T n) ≤ 1 - α * markerMean G J d b T n := by
  let F := fun k => α * b.value G d T (n+k)
  have hp (k) : 0 ≤ F k ∧ F k ≤ 1 := by
    obtain ⟨hl,hu⟩ := cappedMarker_bounds G d b.detector b.outer b.sites b.weight T hw hT (n+k)
    exact ⟨mul_nonneg hα hl,(mul_le_mul_of_nonneg_left hu hα).trans hc⟩
  have hF : Observes I F := by
    intro k k' he
    exact congrArg (α * ·) (cappedMarker_observes G d _ _ _ _ T (n+k) (n+k')
      (fun e h => by rw [Pi.add_apply,Pi.add_apply,he e (hI e h)]))
  have hb (k) : |F k| ≤ 1 := (abs_of_nonneg (hp k).1).trans_le (hp k).2
  have h₁ := sgdom G J D I 0 F hD hd hi hF (fun k => (hp k).1) hb
  have h₂ := sgdom G J D I 0 (fun k => 1 - F k) hD hd hi
    (fun k k' he => congrArg (1 - ·) (hF k k' he)) (fun k => sub_nonneg.mpr (hp k).2)
    (fun k => (abs_of_nonneg (sub_nonneg.mpr (hp k).2)).trans_le (sub_le_self 1 (hp k).1))
  have hJ (e) := (hD e).trans (hd e)
  rw [observe_sub G D _ _ _ (fun _ => le_of_eq abs_one) hb,
    observe_sub G J _ _ _ (fun _ => le_of_eq abs_one) hb,observe_one,observe_one,
    correlation_zero G D hD,correlation_zero G J hJ] at h₂
  unfold F at h₁ h₂
  simp only [observe_const_mul] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- Absolute error in one conditional marker, bounded by the defect
1-r. Its complement is also a nonnegative bounded test. -/
theorem marker_change (b : MarkerBand V) (n : Counts E)
    (hD : ∀ e, 0 ≤ D e) (hd : D ≤ J) (hi : ∀ e, I e → D e = J e)
    (hI : ∀ e, b.visible G d e → I e) (hw : b.Positive)
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1) :
    |α * markerMean G J d b T n - α * markerMean G D d b T n| ≤
      1 - partition_ratio G J D I := by
  obtain ⟨h₁,h₂⟩ := marker_retained G J D I d b n hD hd hi hI hw hT hα hc
  obtain ⟨hl,hu⟩ := markerMean_bounds G D d b hD hw hT n
  have hr := sub_nonneg.mpr (partition_ratio_le_one G J D I hD hd hi)
  have hp := mul_nonneg hr (mul_nonneg hα hl)
  have hq := mul_nonneg hr (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hu hα).trans hc))
  exact abs_le.mpr ⟨by linarith only [h₁,hq],by linarith only [h₂,hp]⟩

theorem prefixWeight_change (b : ℕ → MarkerBand V) (i : ℕ) (n : Counts E)
    (hD : ∀ e, 0 ≤ D e) (hd : D ≤ J) (hi : ∀ e, I e → D e = J e)
    (hI : ∀ j < i, ∀ e, (b j).visible G d e → I e)
    (hw : ∀ j < i, (b j).Positive) (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1) :
    |prefixWeight G J d b T α i n - prefixWeight G D d b T α i n| ≤
      (i : ℝ) * (1 - partition_ratio G J D I) := by
  have h := prefixWeight_compare G J D d b i n (fun e => (hD e).trans (hd e))
    hD hw hT hα hc (fun _ => 1 - partition_ratio G J D I)
    (fun j hj => marker_change G J D I d (b j) n hD hd hi (hI _ hj) (hw _ hj) hT hα hc)
  simpa only [sum_const,card_range,nsmul_eq_mul] using h

theorem prefixWeight_retained (b : ℕ → MarkerBand V) (i : ℕ) (n : Counts E)
    (hD : ∀ e, 0 ≤ D e) (hd : D ≤ J) (hi : ∀ e, I e → D e = J e)
    (hI : ∀ j < i, ∀ e, (b j).visible G d e → I e)
    (hw : ∀ j < i, (b j).Positive) (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1) :
    partition_ratio G J D I ^ i * prefixWeight G D d b T α i n ≤
      prefixWeight G J d b T α i n := by
  have hr := partition_ratio_pos G J D I (fun e => (hD e).trans (hd e)) hD
  unfold prefixWeight IsingResidual.residual
  rw [show partition_ratio G J D I ^ i = ∏ _j ∈ range i, partition_ratio G J D I
    by rw [prod_const,card_range],← prod_mul_distrib]
  apply prod_le_prod
  · intro j hj
    have hu := (markerMean_bounds G D d (b j) hD (hw _ (mem_range.mp hj)) hT n).2
    exact mul_nonneg hr.le (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hu hα).trans hc))
  · intro j hj
    exact (marker_retained G J D I d _ n hD hd hi (hI _ (mem_range.mp hj))
      (hw _ (mem_range.mp hj)) hT hα hc).2

theorem power_defect {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (i : ℕ) :
    1 - r^i ≤ (i : ℝ) * (1-r) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hr' (n := i))) (sub_nonneg.mpr hr')
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,hp]

variable [Fintype V]

/-- The residual in a depleted system, with its actual terminal mask.
Even an arbitrarily small source row is kept at this stage. -/
theorem prefixMass_retained (b : ℕ → MarkerBand V) (i : ℕ)
    (X Y : Set V) (a : V) (h : V → ℝ) (hxy : X ⊆ Y) (hh : ∀ y, 0 ≤ h y)
    (hD : ∀ e, 0 ≤ D e) (hd : D ≤ J) (hi : ∀ e, I e → D e = J e)
    (hI : ∀ j < i, ∀ e, (b j).visible G d e → I e)
    (hw : ∀ j < i, (b j).Positive) (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1) :
    partition_ratio G J D I ^ (i+1) * prefixMass G D Y a h d b T α i ≤
      prefixMass G J X a h d b T α i := by
  let r := partition_ratio G J D I
  have hJ (e) := (hD e).trans (hd e)
  have hr : 0 ≤ r := (partition_ratio_pos G J D I hJ hD).le
  have hp := prefixWeight_bounds G D d b i hD hw hT hα hc
  have hq := prefixWeight_bounds G J d b i hJ hw hT hα hc
  have hp' (n) : |prefixWeight G D d b T α i n| ≤ 1 :=
    (abs_of_nonneg (hp n).1).trans_le (hp n).2
  have hq' (n) : |prefixWeight G J d b T α i n| ≤ 1 :=
    (abs_of_nonneg (hq n).1).trans_le (hq n).2
  have hs := terminal_sgdom G J D I X Y a h (fun _ => prefixWeight G D d b T α i)
    hD hd hi hxy hh (fun _ => prefixWeight_observes G D d b T α i I hI)
    (fun _ n => (hp n).1) (fun _ => hp')
  rw [prefixMass_eq,prefixMass_eq,pow_succ,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left hs (pow_nonneg hr i))
  rw [terminalObserve_eq_sum,terminalObserve_eq_sum,mul_sum]
  apply sum_le_sum
  intro y _
  rw [mul_left_comm,← observe_const_mul]
  apply mul_le_mul_of_nonneg_left _ (terminalWeight_nonneg hh _ _ _)
  have hu (n) : |r^i * prefixWeight G D d b T α i n| ≤ r^i := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hr _)]
    exact mul_le_of_le_one_right (pow_nonneg hr _) (hp' n)
  exact observe_mono _ _ _ hJ hu hq'
    (fun n => prefixWeight_retained G J D I d b i n hD hd hi hI hw hT hα hc)

/-- An absolute version with one additive cost per supplement and
one cost for the source current, paid against the smaller source mass.
In particular there is no requirement that the total cost be small. -/
theorem prefixMass_restore (b : ℕ → MarkerBand V) (i : ℕ)
    (X Y : Set V) (a : V) (h : V → ℝ) (hxy : X ⊆ Y) (hh : ∀ y, 0 ≤ h y)
    (hD : ∀ e, 0 ≤ D e) (hd : D ≤ J) (hi : ∀ e, I e → D e = J e)
    (hI : ∀ j < i, ∀ e, (b j).visible G d e → I e)
    (hw : ∀ j < i, (b j).Positive) (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1)
    {ε : ℝ} (he : 1 - partition_ratio G J D I ≤ ε) :
    prefixMass G D Y a h d b T α i ≤ prefixMass G J X a h d b T α i +
      ((i : ℝ)+1) * ε * terminalRow G D Y a h := by
  have hr := (partition_ratio_pos G J D I (fun e => (hD e).trans (hd e)) hD).le
  have hr' := partition_ratio_le_one G J D I hD hd hi
  have hpow := power_defect hr hr' (i+1)
  rw [Nat.cast_succ] at hpow
  have hb := hpow.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hmass := prefixMass_bounds G D Y a h d b i hD hh hw hT hα hc
  have hε := (sub_nonneg.mpr hr').trans he
  have h₁ := mul_le_mul hb hmass.2 hmass.1 (by positivity)
  have h₂ := prefixMass_retained G J D I d b i X Y a h hxy hh hD hd hi hI hw hT hα hc
  linarith only [h₁,h₂]

end
end IsingCurrent
