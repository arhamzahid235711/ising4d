import Ising4D.formal.AmbientRow

/-!
# Shifted rows and local terminal weights

A single fixed h is translated only by moving the root of G. The upper
bound on h inside the specified box controls near endpoints, whereas the
bound and variation of the full row control arbitrary continuations.
No uniform comparison between tilted and untilted denominators is needed.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Real Finset
open scoped Classical

/-- Full row data in the translated box of radius R. F bounds the row
at its centre. δ is an absolute bound on its change. H bounds each
individual local weight, with the denominator already included. -/
structure TerminalControl (γ : ℝ) (o : Site) (R : ℕ) (h f : Site → ℝ) (H F δ : ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ h y
  mass : ∀ z, maxRadius (z-o) ≤ R → HasSum (fun y => G γ (y-z) * h y) (f z)
  base : f o ≤ F
  variation : ∀ z, maxRadius (z-o) ≤ R → |f z - f o| ≤ δ
  local_weight : ∀ y, maxRadius (y-o) ≤ R → h y ≤ H

variable {γ H F δ : ℝ} {o : Site} {R r : ℕ} {h f : Site → ℝ}

theorem TerminalControl.restrict (t : TerminalControl γ o R h f H F δ) (hr : r ≤ R) :
    TerminalControl γ o r h f H F δ :=
  ⟨t.nonneg,fun z hz => t.mass z (hz.trans hr),t.base,
    fun z hz => t.variation z (hz.trans hr),fun y hy => t.local_weight y (hy.trans hr)⟩

theorem TerminalControl.local_nonneg (t : TerminalControl γ o R h f H F δ) : 0 ≤ H :=
  (t.nonneg o).trans (t.local_weight o (by simp))

theorem TerminalControl.delta_nonneg (t : TerminalControl γ o R h f H F δ) : 0 ≤ δ :=
  (abs_nonneg _).trans (t.variation o (by simp))

theorem TerminalControl.base_nonneg (t : TerminalControl γ o R h f H F δ) (hγ : 0 ≤ γ) :
    0 ≤ F := by
  apply le_trans _ t.base
  rw [← (t.mass o (by simp)).tsum_eq]
  exact tsum_nonneg fun y => mul_nonneg (G_nonneg hγ _) (t.nonneg y)

theorem TerminalControl.row_le (t : TerminalControl γ o R h f H F δ) (z : Site)
    (hz : maxRadius (z-o) ≤ R) : f z ≤ F + δ := by
  have h' := (le_abs_self _).trans (t.variation z hz)
  linarith only [h', t.base]

theorem TerminalControl.finite_le (t : TerminalControl γ o R h f H F δ) (hγ : 0 ≤ γ)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (X : Set S) (z : S) (hz : radiusAt S o z ≤ R) :
    terminalRow (spinGraph S) j X z (fun y => h y.val) ≤ F + δ :=
  (ambient_row_le hγ S j hj hub X z h t.nonneg (t.mass z.val hz)).trans (t.row_le _ hz)

/-- Constant terminal h*, with an unrestricted radius and no variation. -/
theorem chi_control (hγ : 0 ≤ γ) (hs : Summable (G γ)) (o : Site) (R : ℕ) :
    TerminalControl γ o R (fun _ => (chi γ)⁻¹) (fun _ => 1) (chi γ)⁻¹ 1 0 := by
  have hp := zero_lt_one.trans_le (chi_ge_one hγ hs)
  refine ⟨fun _ => inv_nonneg.mpr hp.le,?_,le_rfl,fun _ _ => by simp,fun _ _ => le_rfl⟩
  intro z _
  simpa only [G_row_tsum,mul_inv_cancel₀ hp.ne'] using
    ((G_row_summable hs z).hasSum.mul_right (chi γ)⁻¹)

/-- A deterministic terminal outside the box. The explicit relative
variation is a spin estimate, kept separate from the row summation. -/
theorem fixed_control (hγ : 0 ≤ γ) (o y : Site) (R : ℕ) (hy : R < maxRadius (y-o))
    (hp : 0 < G γ (y-o))
    (hv : ∀ z, maxRadius (z-o) ≤ R → |G γ (y-z) / G γ (y-o) - 1| ≤ δ) :
    TerminalControl γ o R (fixedWeight γ o y) (fun z => G γ (y-z) / G γ (y-o)) 0 1 δ := by
  refine ⟨fixedWeight_nonneg hγ o y,fun z _ => fixedWeight_row _ _ _ z,?_,?_,?_⟩
  · rw [div_self hp.ne']
  · intro z hz
    rw [div_self hp.ne']
    exact hv z hz
  · intro v hv'
    have hne : v ≠ y := fun h => not_le_of_gt hy (h ▸ hv')
    exact le_of_eq (if_neg hne)

/-- An arbitrary real tilt. Control of its exponent by D on a small box
yields variation at most exp D minus one. -/
theorem tilt_control (hγ : 0 ≤ γ) (l : Site →+ ℝ) (hs : Summable (tiltedMass γ l))
    (o : Site) (R : ℕ) {D : ℝ} (hl : ∀ z, maxRadius (z-o) ≤ R → |l (z-o)| ≤ D) :
    TerminalControl γ o R (tiltWeight γ l o) (fun z => exp (l (z-o)))
      (exp D / chi γ) 1 (exp D - 1) := by
  refine ⟨tiltWeight_nonneg hγ l o,fun z _ => tiltWeight_row hγ l hs o z,by simp,?_,?_⟩
  · intro z hz
    rw [sub_self,map_zero,exp_zero]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hl z hz)
    apply abs_le.mpr
    constructor
    · linarith only [h₁,add_one_le_exp (l (z-o)),add_one_le_exp D]
    · exact sub_le_sub_right (exp_le_exp.mpr h₂) _
  · exact fun y hy => tiltWeight_le hγ l hs o y ((le_abs_self _).trans (hl y hy))

end
end IsingLattice
