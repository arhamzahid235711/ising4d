import Ising4D.formal.PalmLocalTransfer

/-!
# Local inverse moments for four independent actual currents

The terminal classes can be selected independently. No restriction is
put on the pairing beyond independence and a common root. Constants are
chosen before s, t, the root, all four terminals and both local radii.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {β θ H K δ η ε σ : ℝ} {L R U M : ℕ} {o : Site}

open Real PalmEstimate Thermal Modified

variable {c₀ C₀ t : ℝ} {W j : ℕ} {a b c d : Site → ℝ}

theorem local_inverse_of_tail {μ : Measure FourCurrents} [IsProbabilityMeasure μ]
    {p x : ℝ} (hx : 0 < x) (hp : 0 ≤ p) (hσ : p < σ) (hK : 0 ≤ K)
    (ht : ∀ u : ℝ, 0 < u → μ.real (localLow o U R u) ≤ K * (u/x)^σ) :
    (∫ P, (localCount o U R P:ℝ)^(-p) ∂μ) ≤ max 1 (momentBudget K p σ) * x^(-p) := by
  have h := valueWeights_inverse (μ := μ) (localCount_measurable o U R)
    (localCount_one o U R) hx hp hσ hK ht
  have he (P : FourCurrents) : (x / (localCount o U R P:ℝ))^p =
      x^p * (localCount o U R P:ℝ)^(-p) := by
    rw [div_rpow hx.le (by positivity),rpow_neg (by positivity),div_eq_mul_inv]
  simp_rw [he] at h
  rw [integral_const_mul] at h
  rw [rpow_neg hx.le,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact h.trans (le_max_right _ _)

/-- Radius R uses paths in the whole U-box. Include the case R=U,
where the denominator is allowed to be the larger spin bubble at M. -/
theorem terminal_local_inverse (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hd : 0 < δ) (hd' : δ < 1) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 2) :
    ∃ K S : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, S ≤ s → ⌊s⌋₊ ≤ rho t →
      ∀ (o : Site) (a b c d : Site → ℝ),
      Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ a → Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ b →
      Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ c → Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ d →
      ∀ R j : ℕ, 1 ≤ R → R ≤ ⌊s^δ⌋₊ → (j = R ∨ (R = ⌊s^δ⌋₊ ∧ j = ⌊s⌋₊)) →
        (∫ P, (localCount o ⌊s^δ⌋₊ R P:ℝ)^(-p) ∂terminalQuad (betaC-t) o a b c d) ≤
          K * (bubble (G (betaC-t)) j)^(-p) := by
  let σ := (p+2)/2
  have hσ : p < σ := by unfold σ; linarith
  have hσ' : σ < 2 := by unfold σ; linarith
  obtain ⟨K,S,hK,h⟩ := terminal_local_tail hc₀ hC₀ hd hd' (hp.trans hσ.le) hσ'
  refine ⟨max 1 (momentBudget K p σ),S,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h,CutoffRange.eventually] with t ht h₁
  obtain ⟨hβ,_,hg⟩ := h₁.subcritical
  intro s hs hm o a b c d ha hb hc hd'' R j hR hR' hj
  letI := terminalQuad_probability hc₀ hβ hg ha hb hc hd''
  exact local_inverse_of_tail (zero_lt_one.trans_le (bubble_one _ (G_zero hβ) j)) hp hσ hK
    (ht s hs hm o a b c d ha hb hc hd'' R j hR hR' hj)

/-- Both conclusions of the local inverse moment corollary, with all
four admissibility hypotheses and the detector written explicitly. -/
theorem invlocal (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hd : 0 < δ) (hd' : δ < 1) {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1) :
    ∃ K S : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, S ≤ s → ⌊s⌋₊ ≤ rho t →
      ∀ (o : Site) (a b c d : Site → ℝ),
      Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ a → Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ b →
      Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ c → Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ d →
      let μ := terminalQuad (betaC-t) o a b c d
      let U := ⌊s^δ⌋₊
      IsProbabilityMeasure μ ∧
      (∀ R : ℕ, 1 ≤ R → R ≤ U →
        (∫ P, (localCount o U R P:ℝ)^(-1-κ) ∂μ) ≤ K * (bubble (G (betaC-t)) R)^(-1-κ)) ∧
      (∫ P, (localCount o U U P:ℝ)^(-1-κ) ∂μ) ≤ K * (bubble (G (betaC-t)) ⌊s⌋₊)^(-1-κ) := by
  obtain ⟨K,S,hK,h⟩ := terminal_local_inverse hc₀ hC₀ hd hd'
    (show 0 ≤ 1+κ by linarith) (by linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (local_scales hd hd' 0)
  refine ⟨K,max S T,hK,?_⟩
  filter_upwards [h,CutoffRange.eventually] with t ht h₁
  obtain ⟨hβ,_,hg⟩ := h₁.subcritical
  intro s hs hm o a b c d ha hb hc hd''
  obtain ⟨hS,hT'⟩ := max_le_iff.mp hs
  obtain ⟨W,hw,_⟩ := hT s hT'
  have hu : 1 ≤ ⌊s^δ⌋₊ := by have := hw.low; have := hw.mid; omega
  have h₂ := ht s hS hm o a b c d ha hb hc hd''
  rw [show -(1+κ) = -1-κ by ring] at h₂
  exact ⟨terminalQuad_probability hc₀ hβ hg ha hb hc hd'',
    fun R hR hR' => h₂ R R hR hR' (.inl rfl),h₂ _ _ hu le_rfl (.inr ⟨rfl,rfl⟩)⟩

end
end IsingLattice.Cylinder
