import Ising4D.formal.TerminalFreeze

/-!
# Freezing to one common stronger-temperature arm

The starred laws at two subcritical temperatures are each compared
to the same finite cylinder at a stronger temperature, possibly
critical. All masks are held fixed during each comparison.
-/

namespace IsingLattice.Temperature
noncomputable section
open IsingCurrent IsingCurrent.Hellinger CurrentSwitch Finset Real Filter
open scoped Classical Topology

variable {S : Finset Site} {m Y : ℕ} {β β' γ η δ ε Z : ℝ} {y : Site}

/-- Every price in this inequality is multiplied by the full mass q
before division, including both source-change prices. -/
theorem single_arithmetic {p q s b a v : ℝ}
    (hz : 0 ≤ Z) (he : 0 ≤ η) (hp : p ≤ q) (hq : 0 < q)
    (h₁ : |b - s*v| ≤ p*(Z*η)) (h₂ : |b-a| ≤ 2*q*δ*Z)
    (h₃ : |s-q| ≤ 2*q*δ) (hv : |v| ≤ Z) :
    |v - a/q| ≤ Z*(η+4*δ) := by
  have ha : |s*v - q*v| ≤ 2*q*δ*Z := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul h₃ hv (abs_nonneg _) ((abs_nonneg _).trans h₃)
  have h₀ := h₁.trans (mul_le_mul_of_nonneg_right hp (mul_nonneg hz he))
  rw [← mul_div_cancel_right₀ v hq.ne', ← sub_div, abs_div,abs_of_pos hq,
    div_le_iff₀ hq]
  rw [abs_le] at h₀ h₂ ha ⊢
  constructor <;> linarith only [h₀.1,h₀.2,h₂.1,h₂.2,ha.1,ha.2]

structure Freeze (β γ : ℝ) (m Y : ℕ) (y : Site) (η δ : ℝ) : Prop where
  lower : 0 ≤ β
  le : β ≤ γ
  subcritical : Summable (G β)
  outer : m ≤ Y
  label : maxRadius y ≤ Y
  positive : 0 < G β y
  ratio : ∀ x, maxRadius x ≤ m → G γ (y-x) ≤ 2*G γ y
  gap : Grid.Comparison β 0 (fixedWeight β 0 y) m m Y η
  temperature : Certified β γ Y δ
  gap_nonneg : 0 ≤ η
  error_pos : 0 < δ

variable (h : Freeze β γ m Y y η δ)

include h in
theorem Freeze.upper_mass : 0 < G γ y :=
  h.positive.trans_le (G_mono h.lower h.le _)

include h in
theorem Freeze.approx_volume :
    ∀ᶠ S : Finset Site in atTop, |finiteCorr S γ (pair 0 y) - G γ y| ≤ G γ y * δ := by
  have ht := finiteCorr_tendsto (h.lower.trans h.le) (pair 0 y)
  have hp := mul_pos h.upper_mass h.error_pos
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hp)] with S hS
  simpa only [Metric.mem_ball,Real.dist_eq,G] using hS.le

include h in
theorem Freeze.row (z p : S) (hz : z.val = y) (hp : p.val = 0)
    (hS : |finiteCorr S γ (pair 0 y) - G γ y| ≤ G γ y * δ) :
    |correlation (spinGraph S) (fun _ => β) (pair p z) - G γ y| ≤ 2*G γ y*δ := by
  have hp' : radiusAt S 0 p ≤ Y := by simp [radiusAt,hp]
  have hz' : radiusAt S 0 z ≤ Y := by simpa only [radiusAt,hz,sub_zero] using h.label
  have ht := h.temperature.finite_spin p z hp' hz'
  rw [← finiteCorr_embed_pair,← finiteCorr_embed_pair,hp,hz,sub_zero] at ht
  rw [← finiteCorr_embed_pair,hp,hz]
  exact (abs_sub_le _ _ _).trans ((add_le_add ht hS).trans_eq (by ring))

include h in
theorem Freeze.pin (z a : S) (hz : z.val = y) (ha : radiusAt S 0 a ≤ m)
    {u : bonds S → ℝ} {X : Set S} (i : Inner S m u X)
    (F : Counts (bonds S) → ℝ) (hf : Observes (insideCut S 0 m) F)
    (hZ : 0 ≤ Z) (hF : ∀ n, |F n| ≤ Z) :
    |pinRaw S (profile u β) X a z F - pinRaw S (profile u γ) X a z F| ≤
      2*G γ y*δ*Z := by
  have hz' : radiusAt S 0 z ≤ Y := by simpa only [radiusAt,hz,sub_zero] using h.label
  have hw : Observes (insideCut S 0 Y) F :=
    fun n l he => hf n l (fun f hh => he f (le_trans hh h.outer))
  have ht := h.temperature.finite_tv u i.range a z (ha.trans h.outer) hz' F hw hZ hF
  rw [hz] at ht
  have h' := ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.ratio a.val (by simpa only [radiusAt,sub_zero] using ha)) h.error_pos.le) hZ)
  unfold pinRaw
  split
  · rw [sub_self,abs_zero]; exact (abs_nonneg _).trans h'
  · exact h'

include h in
theorem Freeze.one :
    ∀ᶠ S : Finset Site in atTop, ∀ z : S, z.val = y →
    ∀ u X, Inner S m u X → ∀ a : S, radiusAt S 0 a ≤ m →
    ∀ Z : ℝ, 0 ≤ Z → ∀ F : Counts (bonds S) → ℝ, Observes (insideCut S 0 m) F →
      (∀ n, |F n| ≤ Z) →
      |starTest S β (profile u β) X a F - pinRaw S (profile u γ) X a z F / G γ y| ≤
        Z * (η+4*δ) := by
  filter_upwards [h.approx_volume, pin_comparison h.lower h.positive h.gap,
    eventually_site 0] with S hS ht h₀ z hz u X i a ha Z hZ F hf hF
  let p : S := ⟨0,h₀⟩
  have hp := ht z hz u X i a p ha rfl Z hZ F hf hF
  rw [hz] at hp
  exact single_arithmetic hZ h.gap_nonneg (G_mono h.lower h.le y) h.upper_mass hp
    (h.pin z a hz ha i F hf hZ hF) (h.row z p hz rfl hS)
    (star_bound h.lower h.subcritical _ (i.bounded h.lower) X a F hF)

/-- One finite-volume cutoff works simultaneously for every admissible
profile, set of deleted terminals, position, test and bound. -/
def Agreement (β β' : ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ᶠ S : Finset Site in atTop,
    ∀ u X, Inner S m u X → ∀ a : S, radiusAt S 0 a ≤ m →
    ∀ Z : ℝ, 0 ≤ Z → ∀ F : Counts (bonds S) → ℝ, Observes (insideCut S 0 m) F →
      (∀ n, |F n| ≤ Z) →
      |starTest S β (profile u β) X a F - starTest S β' (profile u β') X a F| ≤ Z * ε

include h in
theorem Freeze.agree (h' : Freeze β' γ m Y y η δ) :
    Agreement β β' m (2*η+8*δ) := by
  filter_upwards [h.one,h'.one,eventually_site y] with S hs hs' hy u X i a ha Z hZ F hf hF
  have h₁ := hs ⟨y,hy⟩ rfl u X i a ha Z hZ F hf hF
  have h₂ := hs' ⟨y,hy⟩ rfl u X i a ha Z hZ F hf hF
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem Agreement.weaken (q : Agreement β β' m ε) {ε' : ℝ} (he : ε ≤ ε') :
    Agreement β β' m ε' := by
  filter_upwards [q] with S hs u X i a ha Z hZ F hf hF
  exact (hs u X i a ha Z hZ F hf hF).trans (mul_le_mul_of_nonneg_left he hZ)

end
end IsingLattice.Temperature
