import Ising4D.formal.TaylorInput

/-!
# A signed Fourier comparison without a positivity hypothesis

At fixed k compare the transform with the elementary solution
χ/(1+D|k|²χ/2). Divide their difference by χ². At a positive boundary
the nonlinear term in the derivative is nonpositive, by |Ĝ| ≤ χ.
The opposite inequality applies at the negative boundary. The two
comparisons work even at k = 0, without inverting the transform.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Endpoint Thermal
open scoped Topology

variable {α β γ D s E F : ℝ}

def profile (D s : ℝ) := (1 + D*s/2)⁻¹

theorem profile_pos (hD : 0 ≤ D) (hs : 0 ≤ s) : 0 < profile D s := by
  unfold profile
  positivity

theorem profile_le (hD : 0 ≤ D) (hs : 0 ≤ s) : profile D s ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

theorem profile_error (hD : 0 ≤ D) (hs : 0 ≤ s) :
    |profile D s - (1-D*s/2)| ≤ (D*s/2)^2 := by
  have h : profile D s - (1-D*s/2) = (D*s/2)^2 * profile D s := by
    unfold profile
    field_simp
    ring
  rw [h,abs_of_nonneg (mul_nonneg (sq_nonneg _) (profile_pos hD hs).le)]
  exact mul_le_of_le_one_right (sq_nonneg _) (profile_le hD hs)

def signal (D : ℝ) (k : Frequency) (β : ℝ) := chi β / (1+D * scaled k β/2)

def residual (D : ℝ) (k : Frequency) (β : ℝ) :=
  (spinTransform k β - signal D k β) / chi β ^ 2

def defect (k : Frequency) (β : ℝ) :=
  conditionedEndpoint β (wave k) - ratio k β ^ 2

def residualSlope (D : ℝ) (k : Frequency) (β : ℝ) := deriv chi β / chi β ^ 2 *
  (defect k β + (ratio k β - profile D (scaled k β)) *
    (ratio k β + profile D (scaled k β) - 2))

theorem chi_derivative (hβ : 0 < β) (hs : Summable (G β)) : HasDerivAt chi (deriv chi β) β :=
  (chi_hasDerivAt_of_summable hβ hs).differentiableAt.hasDerivAt

theorem signal_derivative (hβ : 0 < β) (hs : Summable (G β)) (hD : 0 ≤ D) (k : Frequency) :
    HasDerivAt (signal D k) (deriv chi β * profile D (scaled k β) ^ 2) β := by
  have hd := chi_derivative hβ hs
  have hx := scaled_nonneg hβ.le hs k
  have hp : 0 < 1 + D*scaled k β/2 := by positivity
  have hg := (((hd.const_mul (square k)).const_mul D).div_const 2).const_add 1
  convert hd.div hg hp.ne' using 1
  unfold profile scaled
  rw [inv_pow,←div_eq_mul_inv]
  congr 1
  ring

theorem residual_eq (hβ : 0 ≤ β) (hs : Summable (G β)) (D : ℝ) (k : Frequency) :
    residual D k β * chi β = ratio k β - profile D (scaled k β) := by
  have hc := chi_pos hβ hs
  unfold residual signal ratio profile
  rw [div_eq_mul_inv (chi β)]
  field_simp
  ring

theorem residual_derivative (hβ : 0 < β) (hs : Summable (G β)) (hD : 0 ≤ D) (k : Frequency) :
    HasDerivAt (residual D k) (residualSlope D k β) β := by
  have hc := chi_pos hβ.le hs
  have hd := (transform_hasDerivAt hβ hs k).sub (signal_derivative hβ hs hD k)
  convert hd.div ((chi_derivative hβ hs).pow 2) (pow_pos hc 2).ne' using 1
  rw [show signal D k β = chi β * profile D (scaled k β) from div_eq_mul_inv _ _]
  unfold residualSlope defect ratio
  field_simp
  ring

theorem residual_contracts (hβ : 0 < β) (hs : Summable (G β)) (hD : 0 ≤ D) (k : Frequency)
    (he : |defect k β| ≤ E) :
    (0 ≤ residual D k β → residualSlope D k β ≤ deriv chi β / chi β ^ 2 * E) ∧
    (residual D k β ≤ 0 → -residualSlope D k β ≤ deriv chi β / chi β ^ 2 * E) := by
  have hc := chi_pos hβ.le hs
  have hd := chi_deriv_pos_of_summable hβ hs
  have hn : ratio k β + profile D (scaled k β) - 2 ≤ 0 := by
    linarith only [(abs_le.mp (ratio_bound hβ.le hs k)).2,
      profile_le hD (scaled_nonneg hβ.le hs k)]
  rw [residualSlope,←residual_eq hβ.le hs D k,←mul_neg]
  constructor
  · intro h
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h hc.le) hn)).trans (abs_le.mp he).2
  · intro h
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h0 := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h hc.le) hn
    linarith only [h0,(abs_le.mp he).1]

/-- Strict comparison against a positive moving upper boundary.
The differential inequality need only hold on the boundary. -/
theorem guard_upper {f f' H H' : ℝ → ℝ} (hag : α ≤ γ)
    (hf : ∀ x ∈ Set.Icc α γ, HasDerivAt f (f' x) x)
    (hh : ∀ x ∈ Set.Icc α γ, HasDerivAt H (H' x) x)
    (h0 : f α ≤ H α) (hc : ∀ x ∈ Set.Icc α γ, f x = H x → f' x < H' x) :
    f γ ≤ H γ := by
  refine image_le_of_deriv_right_lt_deriv_boundary' (f' := f') (B' := H')
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt) h0
    (fun x hx => (hh x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hh x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => hc x (Set.Ico_subset_Icc_self hx)) ⟨hag,le_rfl⟩

/-- Propagation from any subcritical entrance susceptibility. -/
theorem match_from_entry (hα : 0 < α) (hγ : γ < betaC) (hag : α ≤ γ)
    (hD : 0 ≤ D) (hE : 0 < E) (k : Frequency)
    (h0 : |ratio k α - profile D (scaled k α)| ≤ F)
    (he : ∀ b ∈ Set.Icc α γ, |defect k b| ≤ E) :
    |ratio k γ - profile D (scaled k γ)| ≤ (F+2*E) * (chi γ / chi α) := by
  let H := fun b => (F+2*E)/chi α - 2*E/chi b
  let H' := fun b => deriv chi b / chi b ^ 2 * (2*E)
  have hp (b) (hb : b ∈ Set.Icc α γ) := hα.trans_le hb.1
  have hs (b) (hb : b ∈ Set.Icc α γ) := summable_of_lt_betaC
    (hp b hb).le (hb.2.trans_lt hγ)
  have hc (b) (hb : b ∈ Set.Icc α γ) := chi_pos (hp b hb).le (hs b hb)
  have hd (b) (hb : b ∈ Set.Icc α γ) := residual_derivative (hp b hb) (hs b hb) hD k
  have hh (b) (hb : b ∈ Set.Icc α γ) : HasDerivAt H (H' b) b := by
    have d := (chi_derivative (hp b hb) (hs b hb)).inv (hc b hb).ne'
    have d' := (d.const_mul (2*E)).const_sub ((F+2*E)/chi α)
    convert d' using 1
    unfold H'
    ring
  have ha : α ∈ Set.Icc α γ := ⟨le_rfl,hag⟩
  have hg : γ ∈ Set.Icc α γ := ⟨hag,le_rfl⟩
  have hF := (abs_nonneg _).trans h0
  have hi : |residual D k α| ≤ H α := by
    rw [←residual_eq hα.le (hs α ha),abs_mul,abs_of_pos (hc α ha)] at h0
    unfold H
    rw [←sub_div,show F+2*E-2*E=F by ring]
    exact (le_div_iff₀ (hc α ha)).mpr h0
  have hn (b) (hb : b ∈ Set.Icc α γ) : 0 ≤ H b := by
    exact sub_nonneg.mpr (div_le_div₀ (by positivity) (le_add_of_nonneg_left hF)
      (hc α ha) (chi_mono hα.le hb.1 (hs b hb)))
  have hlt (b) (hb : b ∈ Set.Icc α γ) :
      deriv chi b / chi b ^ 2 * E < H' b := by
    have d := chi_deriv_pos_of_summable (hp b hb) (hs b hb)
    have p := hc b hb
    exact mul_lt_mul_of_pos_left (by linarith only [hE]) (by positivity)
  have hu := guard_upper hag hd hh (abs_le.mp hi).2 (fun b hb h =>
    ((residual_contracts (hp b hb) (hs b hb) hD k (he b hb)).1 (h.symm ▸ hn b hb)).trans_lt
      (hlt b hb))
  have hl := guard_upper (f := fun b => -residual D k b) (f' := fun b => -residualSlope D k b)
    hag (fun b hb => (hd b hb).neg) hh (neg_le.mp (abs_le.mp hi).1)
    (fun b hb h => ((residual_contracts (hp b hb) (hs b hb) hD k (he b hb)).2
      (neg_nonneg.mp ((hn b hb).trans_eq h.symm))).trans_lt (hlt b hb))
  have hb : |residual D k γ| ≤ (F+2*E)/chi α :=
    (abs_le.mpr ⟨neg_le.mp hl,hu⟩).trans (sub_le_self _ (div_nonneg (by positivity) (hc γ hg).le))
  rw [←residual_eq (hp γ hg).le (hs γ hg),abs_mul,abs_of_pos (hc γ hg)]
  exact (mul_le_mul_of_nonneg_right hb (hc γ hg).le).trans_eq (by ring)

end
end IsingLattice.Spectral
