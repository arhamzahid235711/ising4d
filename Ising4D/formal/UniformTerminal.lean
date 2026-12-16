import Ising4D.formal.TerminalRatio

/-!
# Terminal rules on the whole range of mark windows

Uniform means that one absolute variation bound and one local
weight bound work at every shift in the box. The denominator and
the value of the realized label do not move when the root moves.
-/

namespace IsingLattice

noncomputable section

open Finset Real
open scoped Classical

def UniformTerminal (γ : ℝ) (o : Site) (R : ℕ) (h : Site → ℝ) (H η : ℝ) : Prop :=
  ∃ f : Site → ℝ, TerminalControl γ o R h f H 1 η ∧ f o = 1

variable {γ c C η H : ℝ} {o y : Site} {r R M D : ℕ} {h : Site → ℝ}

theorem UniformTerminal.nonneg (u : UniformTerminal γ o R h H η) :
    ∀ y, 0 ≤ h y := by
  obtain ⟨_,t,_⟩ := u
  exact t.nonneg

theorem UniformTerminal.restrict (u : UniformTerminal γ o R h H η) (hr : r ≤ R) :
    UniformTerminal γ o r h H η := by
  obtain ⟨f,t,he⟩ := u
  exact ⟨f,t.restrict hr,he⟩

theorem UniformTerminal.enlarge (u : UniformTerminal γ o R h H η) {H' η' : ℝ}
    (hh : H ≤ H') (he : η ≤ η') : UniformTerminal γ o R h H' η' := by
  obtain ⟨f,t,hf⟩ := u
  exact ⟨f,⟨t.nonneg,t.mass,t.base,fun z hz => (t.variation z hz).trans he,
    fun z hz => (t.local_weight z hz).trans hh⟩,hf⟩

theorem UniformTerminal.constant (hγ : 0 ≤ γ) (hs : Summable (G γ)) (o : Site)
    (R : ℕ) (hh : (chi γ)⁻¹ ≤ H) (he : 0 ≤ η) :
    UniformTerminal γ o R (fun _ => (chi γ)⁻¹) H η :=
  (show UniformTerminal γ o R (fun _ => (chi γ)⁻¹) (chi γ)⁻¹ 0 from
    ⟨_,chi_control hγ hs o R,rfl⟩).enlarge hh he

theorem UniformTerminal.fixed (hγ : 0 ≤ γ) (hp : 0 < G γ (y-o))
    (hy : R < maxRadius (y-o)) (hH : 0 ≤ H)
    (hv : ∀ z, maxRadius (z-o) ≤ R → |G γ (y-z) / G γ (y-o) - 1| ≤ η) :
    UniformTerminal γ o R (fixedWeight γ o y) H η :=
  (show UniformTerminal γ o R (fixedWeight γ o y) 0 η from
    ⟨_,fixed_control hγ o y R hy hp hv,div_self hp.ne'⟩).enlarge hH le_rfl

theorem UniformTerminal.later (hγ : γ ∈ Set.Icc 0 betaC) (hc : 0 < c)
    (u : CoarseSpin γ c M) (hy : maxRadius (y-o) ≤ M) (hD : 2 ≤ D)
    (hlog : log (2+(M:ℝ)) ≤ D) (hsep : D^2*R ≤ maxRadius (y-o))
    (hR : 0 < R) (hη : gradientCost / c / D ≤ η) (hH : 0 ≤ H) :
    UniformTerminal γ o R (fixedWeight γ o y) H η := by
  have h₁ : 4*R ≤ maxRadius (y-o) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD 2)).trans hsep
  apply UniformTerminal.fixed hγ.1 (u.positive hc _ hy) (by omega) hH
  intro z hz
  have he := u.ratio hγ hc hy hD hlog ((Nat.mul_le_mul_left _ hz).trans hsep) hη
  rwa [sub_sub_sub_cancel_right] at he

theorem UniformTerminal.far (hγ : γ ∈ Set.Icc 0 betaC) (hc : 0 < c)
    (hC : 0 ≤ C) (hL : C ≤ log (2+(M:ℝ))) (hy : M ≤ maxRadius (y-o))
    (hp : c ≤ G γ (y-o) * (1+(maxRadius (y-o):ℝ))^2 * log (2+(maxRadius (y-o):ℝ))^C)
    (hD : 2 ≤ D) (hd : log (2+(M:ℝ))^C ≤ D) (hsep : D^2*R ≤ M)
    (hM : 0 < M) (hη : gradientCost / c / D ≤ η) (hH : 0 ≤ H) :
    UniformTerminal γ o R (fixedWeight γ o y) H η := by
  have h₁ : 4*R ≤ M := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD 2)).trans hsep
  have h₀ : 0 < G γ (y-o) := by
    by_contra! h
    rw [le_antisymm h (G_nonneg hγ.1 _),zero_mul,zero_mul] at hp
    exact not_lt.mpr hp hc
  apply UniformTerminal.fixed hγ.1 h₀ (by omega) hH
  intro z hz
  have he := ratio_far hγ hc hC hL hy hp hD hd ((Nat.mul_le_mul_left _ hz).trans hsep) hη
  rwa [sub_sub_sub_cancel_right] at he

/-- A tilt l whose norm on the sup-norm unit ball is at most C/M.
The constant C can include the change between Euclidean and sup norms.
There is no upper bound on the tilted partition divided by χ. -/
theorem UniformTerminal.tilt (hγ : 0 ≤ γ) (l : Site →+ ℝ) (hs : Summable (tiltedMass γ l))
    (o : Site) (hC : 0 ≤ C) (hl : ∀ z, |l z| * M ≤ C * maxRadius z)
    (hM : 0 < M) (hD : 1 ≤ D) (hsep : D*R ≤ M)
    (hη : C * exp C / D ≤ η) (hH : exp C / chi γ ≤ H) :
    UniformTerminal γ o R (tiltWeight γ l o) H η := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hd₀ : 0 < (D:ℝ) := zero_lt_one.trans_le hd
  have hM₀ : 0 < (M:ℝ) := by exact_mod_cast hM
  have hu (z : Site) (hz : maxRadius (z-o) ≤ R) : |l (z-o)| ≤ C / D := by
    have h₁ : (D:ℝ) * maxRadius (z-o) ≤ M := by
      exact_mod_cast (Nat.mul_le_mul_left D hz).trans hsep
    have h₂ := mul_le_mul_of_nonneg_left h₁ hC
    apply (le_div_iff₀ hd₀).mpr
    apply le_of_mul_le_mul_right _ hM₀
    linarith only [h₂,mul_le_mul_of_nonneg_right (hl (z-o)) hd₀.le]
  have hv : UniformTerminal γ o R (tiltWeight γ l o) (exp (C/D) / chi γ)
      (exp (C/D)-1) :=
    ⟨_,tilt_control hγ l hs o R hu,by simp⟩
  have hD' := div_le_self hC hd
  have he := exp_le_exp.mpr hD'
  apply hv.enlarge
  · have hχ := zero_le_one.trans (chi_ge_one hγ (chi_le_tilt hγ l hs).1)
    exact (div_le_div_of_nonneg_right he hχ).trans hH
  · have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-(C/D))) (exp_pos (C/D)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at hh
    have hx := mul_le_mul_of_nonneg_right he (div_nonneg hC hd₀.le)
    apply le_trans _ hη
    rw [mul_div_right_comm]
    linarith only [hh,hx]

end
end IsingLattice
