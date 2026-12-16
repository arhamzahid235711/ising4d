import Ising4D.formal.CollarScale

/-!
# The neutral crossing estimate in a finite 4D Ising system

This file uses two homogeneous inputs, InfraredMajorant and SharpEnvelope.
There is no hypothesis about the number of crossings, the distribution
of cluster sizes, or the probability of reaching any endpoint in a
reduced graph. Both source masses stay in front of the final estimate.
-/

namespace IsingLattice

noncomputable section

open Real Filter Finset IsingCurrent CurrentSwitch
open scoped Classical

/-- The threshold for the number of distinct sites in one window. -/
def crossingBudget (m : ℕ) : ℝ := (m : ℝ)^2 / crossingLog m

/-- A concrete sufficient cutoff at each of the two scales. -/
structure CrossingReady (β B : ℝ) (m : ℕ) : Prop where
  large : 16 ≤ m
  log_one : 1 ≤ crossingLog m
  tail : SoftTail β 32 m 12 B

theorem eventually_crossingReady {β A B c : ℝ} (h : SharpEnvelope β A B c) :
    ∀ᶠ m in atTop, CrossingReady β B m := by
  have hlog : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, hlog.eventually (eventually_ge_atTop 1),
    eventually_softTail h (by norm_num : 0 < (32:ℕ)) 12] with m hm hl ht
  exact ⟨hm,crossingLog_one (by omega) hl,ht⟩

theorem CrossingReady.pos {β B : ℝ} {m : ℕ} (h : CrossingReady β B m) : 0 < m := by
  have := h.large
  omega

theorem CrossingReady.budget_pos {β B : ℝ} {m : ℕ} (h : CrossingReady β B m) :
    0 < crossingBudget m :=
  div_pos (pow_pos (Nat.cast_pos.mpr h.pos) _) (zero_lt_one.trans_le h.log_one)

theorem CrossingReady.scale_budget {β B : ℝ} {m : ℕ} (h : CrossingReady β B m) :
    crossingScale m * crossingBudget m = 1 := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr h.pos
  have hl : 0 < crossingLog m := zero_lt_one.trans_le h.log_one
  unfold crossingScale crossingBudget
  field_simp

/-- Every set of marks used at scale m fits into a box of radius 4m.
A deliberately coarse constant keeps the powers visible. -/
def boxFactor : ℝ := 9^4

def shortFactor (B C : ℝ) : ℝ := boxFactor * (exp 1 * (324 * B * C))

def neutralFactor (B C : ℝ) : ℝ :=
  boxFactor^2 * (64 * C)^2 * (1 + 2 * shortFactor B C)

theorem boxFactor_pos : 0 < boxFactor := by unfold boxFactor; positivity

theorem shortFactor_nonneg {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ shortFactor B C := by unfold shortFactor boxFactor; positivity

theorem neutralFactor_nonneg {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ neutralFactor B C := by
  have := shortFactor_nonneg hB hC
  unfold neutralFactor
  positivity

theorem boxFactor_card {n R m : ℕ} (h : n ≤ (2*R+1)^4) (hr : R ≤ 4*m) (hm : 0 < m) :
    (n : ℝ) ≤ boxFactor * (m : ℝ)^4 := by
  have h' : n ≤ (9*m)^4 := h.trans (Nat.pow_le_pow_left (by omega) _)
  rw [mul_pow] at h'
  unfold boxFactor
  exact_mod_cast h'

/-- Sum a pointwise upper bound over a finite set using a real cardinal
estimate, without a sign restriction on the tested values. -/
theorem sum_with_card {α : Type*} (P : Finset α) (f : α → ℝ) {M b : ℝ}
    (hP : (P.card : ℝ) ≤ M) (hb : 0 ≤ b) (hf : ∀ z ∈ P, f z ≤ b) :
    ∑ z ∈ P, f z ≤ M * b := by
  apply (sum_le_sum hf).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hP hb

theorem double_sum_with_card {α : Type*} (P Q : Finset α) (f : α → α → ℝ)
    {M N b : ℝ} (hP : (P.card : ℝ) ≤ M) (hQ : (Q.card : ℝ) ≤ N)
    (hb : 0 ≤ b) (hf : ∀ z ∈ P, ∀ w ∈ Q, f z w ≤ b) :
    ∑ z ∈ P, ∑ w ∈ Q, f z w ≤ M * (N * b) := by
  exact sum_with_card P _ hP (mul_nonneg ((Nat.cast_nonneg _).trans hQ) hb)
    (fun z hz => sum_with_card Q _ hQ hb (hf z hz))

/-- Upper bound for a long leg in any subgraph. -/
theorem far_correlation {β C : ℝ} (hβ : 0 ≤ β) (hIR : InfraredMajorant β C)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (M : ℕ) (hM : 0 < M) (z w : S) (hfar : M ≤ 8 * spinDistance S z w) :
    correlation (spinGraph S) j (pair z w) ≤ 64 * C / (M : ℝ)^2 := by
  apply (le_div_iff₀ (by positivity : 0 < (M : ℝ)^2)).mpr
  let d := maxRadius (w.val-z.val)
  have h : (M : ℝ) ≤ 8 * (1 + (d : ℝ)) := by
    exact_mod_cast (show M ≤ 8 * (1 + d) from hfar.trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
  calc
    _ ≤ G β (w.val-z.val) * (8 * (1 + (d : ℝ)))^2 :=
      mul_le_mul (spin_corr_le S j β hj hβ hub _ _)
        (pow_le_pow_left₀ (Nat.cast_nonneg M) h 2) (sq_nonneg _) (G_nonneg hβ _)
    _ = 64 * (G β (w.val-z.val) * (1 + (d : ℝ))^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hIR _) (by norm_num)

theorem radial_separation {m M : ℕ} (hgap : 32*m ≤ M)
    (S : Finset Site) (z w : S) (hz : z ∈ heightBand (spinRadius S) m (4*m))
    (hw : w ∈ heightBand (spinRadius S) ((M+3)/4) M) :
    M ≤ 8 * spinDistance S z w := by
  have hu := (mem_filter.mp hz).2.2
  have hv := (mem_filter.mp hw).2.1
  have hc := ((spin_radial S).change z w).2
  omega


/-- For each mark in the deficient window the short initial path costs
a factor of n⁻⁸. Summing even over a whole ball leaves n⁻⁴, while the
far leg retains M⁻². Both deficient-window cases use this estimate. -/
theorem short_exit_rate {β B C : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (n M : ℕ) (hn : CrossingReady β B n) (hM : 0 < M)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (U : Finset S) (a y : S) (R D : ℕ) (hR : R ≤ n) (hD : 2*D ≤ R) (hd : n ≤ 32*D)
    (hU : ∀ u ∈ heightLevel (spinDistance S a) R, ∀ v, spinDistance S u v ≤ D → v ∈ U)
    (hfar : ∀ u ∈ heightLevel (spinDistance S a) R, M ≤ 8 * spinDistance S u y) :
    shortExitPrice (spinGraph S) j U (crossingScale n) (crossingBudget n)
      (spinDistance S a) R a y ≤
      shortFactor B C / (n : ℝ)^4 * (64 * C / (M : ℝ)^2) := by
  have hcard := boxFactor_card (spin_level_card S a R) (m := n) (by omega) hn.pos
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn.pos
  unfold shortExitPrice
  rw [hn.scale_budget]
  let H := 324 * B * C / (n : ℝ)^8
  let T := 64 * C / (M : ℝ)^2
  have hH : 0 ≤ H := by unfold H; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  refine le_trans (sum_with_card _ _ hcard
    (mul_nonneg (mul_nonneg (exp_pos 1).le hH) hT) ?_) ?_
  · intro u hu
    have hdu : 2*D ≤ spinDistance S u a := by
      rw [spinDistance, maxRadius_symm]
      exact hD.trans_eq (mem_filter.mp hu).2.symm
    have hc := collar_power (p := 8) hn.pos hβ hB hC hIR hn.tail S j U D u a hj hub
      (by omega) hd hdu (hU u hu)
    rw [IsingCurrent.pair_comm u a] at hc
    have hleg :
        correlation (spinGraph S)
          (soften j (windowCost (spinGraph S) U (crossingScale n))) (pair a u) ≤ H := by
      apply (le_div_iff₀ (by positivity : 0 < (n : ℝ)^8)).mpr
      have h1 : (1 : ℝ) ≤ (1 + (spinDistance S u a : ℝ))^2 :=
        one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have h2 := le_mul_of_one_le_right (correlation_nonneg (spinGraph S) _ (pair a u)
        (soften_nonneg (windowCost (spinGraph S) U (crossingScale n)) hj)) h1
      exact (mul_le_mul_of_nonneg_right h2 (pow_nonneg hpos.le 8)).trans hc
    exact mul_le_mul (mul_le_mul_of_nonneg_left hleg (exp_pos 1).le)
      (far_correlation hβ hIR S j hj hub M hM u y (hfar u hu))
      (correlation_nonneg _ _ _ hj) (mul_nonneg (exp_pos _).le hH)
  · apply le_of_eq
    unfold H T shortFactor
    field_simp
    ring

/-- The scalar computation behind the three contributions in the
neutral crossing estimate. The inner deficit still pays one full outer
threshold. That division is essential when M is much larger than m. -/
theorem neutral_three_prices {m M L T Q D F : ℝ} (hm : 1 ≤ m) (hgap : m ≤ M)
    (hL : 1 ≤ L) (hT : 1 ≤ T) (hF : 0 ≤ F) :
    Q * m^4 * (Q * M^4 * (D / M^2 * (D / M^2))) / ((m^2 / L) * (M^2 / T)) +
    Q * m^4 * (Q * M^4 * (F / m^4 * (D / M^2) * (D / M^2))) / (M^2 / T) +
    Q * m^4 * (Q * M^4 * (F / M^4 * (D / M^2) * (D / M^2))) ≤
    Q^2 * D^2 * (1 + 2 * F) * (m^2 * L * T / M^2) := by
  have hm' := zero_lt_one.trans_le hm
  have hM' := hm'.trans_le hgap
  have hL' := zero_lt_one.trans_le hL
  have hT' := zero_lt_one.trans_le hT
  let R := m^2 * L * T / M^2
  have h1 : T / M^2 ≤ R := div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hT'.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) hL))
    (sq_nonneg M)
  have h2 : m^4 / M^4 ≤ R := by
    have h : m^2 / M^2 ≤ 1 :=
      (div_le_one (by positivity : 0 < M^2)).mpr (pow_le_pow_left₀ hm'.le hgap 2)
    calc
      _ = m^2 / M^2 * (m^2 / M^2) := by ring
      _ ≤ m^2 / M^2 := mul_le_of_le_one_right (by positivity) h
      _ ≤ _ := div_le_div_of_nonneg_right
        ((le_mul_of_one_le_right (sq_nonneg m) hL).trans
          (le_mul_of_one_le_right (by positivity) hT)) (sq_nonneg M)
  have hn : 0 ≤ Q^2 * D^2 * F := by positivity
  calc
    _ = Q^2 * D^2 * R + Q^2 * D^2 * F * (T / M^2) +
        Q^2 * D^2 * F * (m^4 / M^4) := by
      unfold R
      field_simp
      ring
    _ ≤ Q^2 * D^2 * R + Q^2 * D^2 * F * R + Q^2 * D^2 * F * R :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hn))
        (mul_le_mul_of_nonneg_left h2 hn)
    _ = _ := by unfold R; ring


theorem inner_short_rate {β B C : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (m M : ℕ) (hm : CrossingReady β B m) (hgap : 32*m ≤ M)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (z w : S) (hz : z ∈ heightLevel (spinRadius S) (2*m))
    (hw : w ∈ heightBand (spinRadius S) ((M+3)/4) M) :
    shortExitPrice (spinGraph S) j (heightBand (spinRadius S) m (4*m))
      (crossingScale m) (crossingBudget m) (spinDistance S z) (m/2) z w ≤
      shortFactor B C / (m : ℝ)^4 * (64 * C / (M : ℝ)^2) := by
  have hgeom := (inner_exit_geometry _ _ _ m M z w (spin_radial S) hgap hz hw).2
  have h := hm.large
  apply short_exit_rate hβ hB hC hIR m M hm (by omega) S j hj hub _ z w (m/2) (m/4)
    (by omega) (by omega) (by omega) hgeom
  intro u hu
  have hu' := hgeom u hu u (by simp [spinDistance])
  exact radial_separation hgap S u w hu' hw

theorem outer_short_rate {β B C : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (m M : ℕ) (hm : 0 < m) (hM : CrossingReady β B M)
    (hgap : 32*m ≤ M) (S : Finset Site) (j : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (z w : S) (hz : z ∈ heightLevel (spinRadius S) (2*m))
    (hw : w ∈ heightLevel (spinRadius S) (M/2)) :
    shortExitPrice (spinGraph S) j (heightBand (spinRadius S) ((M+3)/4) M)
      (crossingScale M) (crossingBudget M) (spinDistance S w) (M/8) w z ≤
      shortFactor B C / (M : ℝ)^4 * (64 * C / (M : ℝ)^2) := by
  have hgeom := (outer_exit_geometry _ _ _ m M z w (spin_radial S) hm hgap hz hw).2
  apply short_exit_rate hβ hB hC hIR M M hM hM.pos S j hj hub _ w z (M/8) (M/16)
    (by omega) (by omega) (by omega) hgeom
  intro u hu
  have hu' := hgeom u hu u (by simp [spinDistance])
  have hz' : z ∈ heightBand (spinRadius S) m (4*m) := by
    simp only [heightLevel, heightBand, mem_filter, mem_univ, true_and] at hz ⊢
    omega
  rw [spinDistance, maxRadius_symm]
  exact radial_separation hgap S z u hz' hu'

/-- Bound on the three terms inside the neutral crossing estimate.
The inputs do not include any crossing probability. -/
theorem neutral_prices {β B C : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (m M : ℕ)
    (hm : CrossingReady β B m) (hM : CrossingReady β B M) (hgap : 32*m ≤ M)
    (S : Finset Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hk : ∀ e, 0 ≤ k e) (hvk : ∀ e, k e ≤ β) :
    let P := heightLevel (spinRadius S) (2*m)
    let Q := heightLevel (spinRadius S) (M/2)
    let U := heightBand (spinRadius S) m (4*m)
    let W := heightBand (spinRadius S) ((M+3)/4) M
    let g := fun z w => correlation (spinGraph S) j (pair z w)
    let f := fun z w => correlation (spinGraph S) k (pair z w)
    (∑ z ∈ U, ∑ w ∈ W, g z w * f z w) / (crossingBudget m * crossingBudget M) +
    (∑ z ∈ P, ∑ w ∈ W, shortExitPrice (spinGraph S) j U (crossingScale m)
      (crossingBudget m) (spinDistance S z) (m/2) z w * f z w) / crossingBudget M +
    (∑ z ∈ P, ∑ w ∈ Q, shortExitPrice (spinGraph S) j W (crossingScale M)
      (crossingBudget M) (spinDistance S w) (M/8) w z * f z w) ≤
      neutralFactor B C * ((m : ℝ)^2 * crossingLog m * crossingLog M / (M : ℝ)^2) := by
  intro P Q U W g f
  let D := 64 * C / (M : ℝ)^2
  have hd : 0 ≤ D := by unfold D; positivity
  have hf (z : S) (hz : z ∈ U) (w : S) (hw : w ∈ W) : f z w ≤ D :=
    far_correlation hβ hIR S k hk hvk M hM.pos z w (radial_separation hgap S z w hz hw)
  have hp : P ⊆ U := by
    intro z hz
    simp only [P,U,heightLevel,heightBand,mem_filter,mem_univ,true_and] at hz ⊢
    omega
  have hq : Q ⊆ W := by
    intro w hw
    simp only [Q,W,heightLevel,heightBand,mem_filter,mem_univ,true_and] at hw ⊢
    have := hM.large
    omega
  have hp' := boxFactor_card (spin_level_origin_card S (2*m)) (m := m) (by omega) hm.pos
  have hq' := boxFactor_card (spin_level_origin_card S (M/2)) (m := M) (by omega) hM.pos
  have hu' := boxFactor_card (spin_band_card S m (4*m)) le_rfl hm.pos
  have hw' := boxFactor_card (spin_band_card S ((M+3)/4) M) (m := M) (by omega) hM.pos
  have hF := shortFactor_nonneg hB hC
  have hn := neutral_three_prices (Q := boxFactor) (D := 64*C)
    (show (1:ℝ) ≤ m by exact_mod_cast hm.pos)
    (show (m:ℝ) ≤ M by exact_mod_cast (show m ≤ M by omega)) hm.log_one hM.log_one hF
  apply le_trans _ hn
  refine add_le_add (add_le_add
    (div_le_div_of_nonneg_right ?_ (mul_pos hm.budget_pos hM.budget_pos).le)
    (div_le_div_of_nonneg_right ?_ hM.budget_pos.le)) ?_
  · apply double_sum_with_card _ _ _ hu' hw' (mul_nonneg hd hd)
    intro z hz w hw
    exact mul_le_mul
      (far_correlation hβ hIR S j hj hub M hM.pos z w (radial_separation hgap S z w hz hw))
      (hf z hz w hw) (correlation_nonneg _ _ _ hk) hd
  · apply double_sum_with_card _ _ _ hp' hw' (by positivity)
    intro z hz w hw
    exact mul_le_mul (inner_short_rate hβ hB hC hIR m M hm hgap S j hj hub z w hz hw)
      (hf z (hp hz) w hw) (correlation_nonneg _ _ _ hk) (by positivity)
  · apply double_sum_with_card _ _ _ hp' hq' (by positivity)
    intro z hz w hw
    exact mul_le_mul (outer_short_rate hβ hB hC hIR m M hm.pos hM hgap S j hj hub z w hz hw)
      (hf z (hp hz) w (hq hw)) (correlation_nonneg _ _ _ hk) (by positivity)


/-- The finite four-dimensional neutral crossing estimate. The local
annulus uses only bonds with both endpoints in the indicated band.
Arbitrary reductions on the two sides can differ between currents.
The conclusion retains both original source masses, including when a
source pair is unsupported or repeated. -/
theorem neutral_rate {β B C : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (m M : ℕ)
    (hm : CrossingReady β B m) (hM : CrossingReady β B M) (hgap : 32*m ≤ M)
    (S : Finset Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hk : ∀ e, 0 ≤ k e) (hvk : ∀ e, k e ≤ β)
    (hjk : ∀ e, ¬ Detector.belt (spinGraph S) (spinRadius S) m M e → j e = k e)
    (a x b y : S) :
    pairW (spinGraph S) j k (pair a x) (pair b y)
      (neutralCount (spinGraph S) (Detector.belt (spinGraph S) (spinRadius S) m M)
        (MeetsBoth (heightLevel (spinRadius S) (2*m)) (heightLevel (spinRadius S) (M/2)))
        a x b y) ≤
      correlation (spinGraph S) j (pair a x) * correlation (spinGraph S) k (pair b y) *
        (neutralFactor B C * ((m : ℝ)^2 * crossingLog m * crossingLog M / (M : ℝ)^2)) := by
  apply (neutral_radial_cost (spinGraph S) j k (spinRadius S) (spinDistance S)
    m M a x b y (crossingBudget m) (crossingBudget M) (crossingScale m) (crossingScale M)
    (spin_radial S) hm.pos hgap hm.budget_pos hM.budget_pos
    (crossingScale_pos hm.pos).le (crossingScale_pos hM.pos).le hj hk hjk).trans
  exact mul_le_mul_of_nonneg_left (neutral_prices hβ hB hC hIR m M hm hM hgap S j k hj hub hk hvk)
    (mul_nonneg (correlation_nonneg _ _ _ hj) (correlation_nonneg _ _ _ hk))

/-- A common lower cutoff works for every larger M, every finite volume,
and every allowed pair of bond strengths in the statement of (neutral).
The two homogeneous spin hypotheses are explicit. -/
theorem uniform_neutral_crossings {β A B C c : ℝ}
    (h : SharpEnvelope β A B c) (hIR : InfraredMajorant β C) (hC : 0 ≤ C) :
    ∃ m₀ : ℕ, ∀ m M : ℕ, m₀ ≤ m → 32*m ≤ M →
      ∀ (S : Finset Site) (j k : bonds S → ℝ),
        (∀ e, 0 ≤ j e) → (∀ e, j e ≤ β) → (∀ e, 0 ≤ k e) → (∀ e, k e ≤ β) →
        (∀ e, ¬ Detector.belt (spinGraph S) (spinRadius S) m M e → j e = k e) →
      ∀ a x b y : S,
      pairW (spinGraph S) j k (pair a x) (pair b y)
        (neutralCount (spinGraph S) (Detector.belt (spinGraph S) (spinRadius S) m M)
          (MeetsBoth (heightLevel (spinRadius S) (2*m)) (heightLevel (spinRadius S) (M/2)))
          a x b y) ≤
        correlation (spinGraph S) j (pair a x) * correlation (spinGraph S) k (pair b y) *
          (neutralFactor B C * ((m : ℝ)^2 * crossingLog m * crossingLog M / (M : ℝ)^2)) := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (eventually_crossingReady h)
  refine ⟨m₀, fun m M hm hgap => ?_⟩
  exact neutral_rate h.positive.le h.constant_nonneg hC hIR m M
    (hm₀ m hm) (hm₀ M (by omega)) hgap

end
end IsingLattice
