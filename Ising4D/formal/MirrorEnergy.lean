import Ising4D.formal.SpinMirror

/-!
# The Ising energy of exchanges across a mirror

On a symmetric finite graph, write the energy as the average over a
configuration and its reflection. In the exchange bits this cancels the
terms linear in the odd part of a spin. A bond across the plane adds a
constant if it connects a mirror pair. No positivity is needed for its
odd product. Every other bond has nonnegative strength in the new model.
-/

namespace IsingCurrent.Mirror
noncomputable section
open CurrentSwitch Finset
variable {V E : Type*} (R : Mirror V) (G : Bonds E V)

/-- Symmetry under reflection of the entire spin assignment. -/
def Symmetric [Fintype E] (J : E → ℝ) : Prop :=
  ∀ σ : Bits V, energy G J (σ ∘ R.reflect) = energy G J σ

variable [DecidableEq V]

/-- On collapsed orbits retain the original label but with strength zero. -/
def exchangeGraph : Bonds E V where
  left e := if R.rep (G.left e) = R.rep (G.right e) then G.left e else R.rep (G.left e)
  right e := if R.rep (G.left e) = R.rep (G.right e) then G.right e else R.rep (G.right e)
  ne e := by
    split
    · exact G.ne e
    · assumption

def exchangeStrength (J : E → ℝ) (σ : Bits V) (e : E) : ℝ :=
  if R.rep (G.left e) = R.rep (G.right e) then 0
  else J e * (R.oddPart σ (G.left e) * R.oddPart σ (G.right e))

theorem exchangeStrength_nonneg {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (h : ∀ e, R.Allowed (G.left e) (G.right e)) (σ : Bits V) (e : E) :
    0 ≤ R.exchangeStrength G J σ e := by
  unfold exchangeStrength
  split
  · exact le_rfl
  · rename_i he
    exact mul_nonneg (hJ e) (R.oddPart_mul σ (h e) he)

def fixedTerm (J : E → ℝ) (σ : Bits V) (e : E) : ℝ :=
  J e * (R.mid σ (G.left e) * R.mid σ (G.right e) +
    if R.rep (G.left e) = R.rep (G.right e) then
      R.oddPart σ (G.left e) * R.oddPart σ (G.right e) else 0)

theorem exchangeTerm (J : E → ℝ) (σ η : Bits V) (e : E) :
    let τ := R.swap (η + σ) σ
    (J e * (sign (τ (G.left e)) * sign (τ (G.right e))) +
      J e * (sign (τ (R.reflect (G.left e))) * sign (τ (R.reflect (G.right e))))) / 2 =
      R.fixedTerm G J σ e + R.exchangeStrength G J σ e *
        (sign (η ((R.exchangeGraph G).left e)) * sign (η ((R.exchangeGraph G).right e))) := by
  dsimp only
  simp only [R.swap_sign, R.mid_reflect, R.oddPart_reflect, R.rep_reflect,
    exchangeStrength, exchangeGraph, fixedTerm]
  by_cases h : R.rep (G.left e) = R.rep (G.right e)
  · rw [if_pos h, if_pos h, h]
    rcases sign_cases (η (R.rep (G.right e))) with k|k <;> rw [k] <;> ring
  · simp only [if_neg h]
    ring

variable [Fintype E] {J : E → ℝ}

theorem exchangeEnergy (h : R.Symmetric G J) (σ η : Bits V) :
    energy G J (R.swap (η + σ) σ) =
      (∑ e, R.fixedTerm G J σ e) +
        energy (R.exchangeGraph G) (R.exchangeStrength G J σ) η := by
  let τ := R.swap (η + σ) σ
  have h₀ : energy G J τ = (energy G J τ + energy G J (τ ∘ R.reflect))/2 := by
    rw [h τ]
    ring
  rw [h₀]
  simp only [energy, Function.comp_apply, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  exact Finset.sum_congr rfl fun e _ => R.exchangeTerm G J σ η e

theorem exchangeWeight (h : R.Symmetric G J) (σ η : Bits V) :
    spinWeight G J (R.swap (η + σ) σ) = Real.exp (∑ e, R.fixedTerm G J σ e) *
      spinWeight (R.exchangeGraph G) (R.exchangeStrength G J σ) η := by
  rw [spinWeight, R.exchangeEnergy G h, Real.exp_add, spinWeight]

end
end IsingCurrent.Mirror
