import Ising4D.formal.CoarseSpin
import Ising4D.formal.SlidingGradient
import Ising4D.formal.TerminalControl

/-!
# Shifted point terminals, including arbitrarily distant labels

The gradient is uniform before division. A lower spin bound at the
specified endpoint pays for the denominator. A logarithmic power
divided by distance is decreasing beyond an explicit threshold,
so no upper restriction on the distance to that endpoint is needed.
-/

namespace IsingLattice

noncomputable section

open Finset Real
open scoped Classical

variable {γ c C η : ℝ} {x z : Site} {M D : ℕ}

def gradientCost : ℝ := 32 * Sliding.unitCost

theorem gradientCost_pos : 0 < gradientCost :=
  mul_pos (by norm_num) Sliding.unitCost_pos

theorem ratio_of_gradient (hγ : γ ∈ Set.Icc 0 betaC) (hp : 0 < G γ z)
    (hx : 4*maxRadius x ≤ maxRadius z)
    (hr : gradientCost * maxRadius x ≤ η * (G γ z * (1+(maxRadius z:ℝ))^3)) :
    |G γ (z-x) / G γ z - 1| ≤ η := by
  have hu := l1_le_of_mem_box (maxRadius_le.mp (le_refl (maxRadius x)))
  have ht : (l1 x:ℝ) ≤ 4*(maxRadius x:ℝ) := by exact_mod_cast hu
  have hg := mul_le_mul_of_nonneg_right ht Sliding.unitCost_pos.le
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+(maxRadius z:ℝ))^3)
  unfold gradientCost at hr
  linarith only [Sliding.path_bound hγ.1 hγ.2 hx,hg,hr]

theorem ratio_of_log (hγ : γ ∈ Set.Icc 0 betaC) (hc : 0 < c)
    {L : ℝ} (hz : c ≤ G γ z * (1+(maxRadius z:ℝ))^2 * L)
    (hD : 2 ≤ D) (hx : 4 * maxRadius x ≤ maxRadius z)
    (hsep : L * D * maxRadius x ≤ 1 + (maxRadius z:ℝ))
    (hη : gradientCost / c / D ≤ η) :
    |G γ (z-x) / G γ z - 1| ≤ η := by
  have hg := G_nonneg hγ.1 z
  have hd : 0 < (D:ℝ) := by exact_mod_cast show 0 < D by omega
  have hp : 0 < G γ z := by
    by_contra! h
    rw [le_antisymm h hg,zero_mul,zero_mul] at hz
    exact not_lt.mpr hz hc
  apply ratio_of_gradient hγ hp hx
  have h₁ := mul_le_mul_of_nonneg_right hz (show 0 ≤ (D:ℝ)*maxRadius x by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hsep (show 0 ≤ G γ z * (1+(maxRadius z:ℝ))^2 by positivity)
  have h₃ : c * D * maxRadius x ≤ G γ z * (1+(maxRadius z:ℝ))^3 := by
    linarith only [h₁,h₂]
  have hC := gradientCost_pos
  have hv := (div_le_iff₀ hd).mp hη
  have he := (div_le_iff₀ hc).mp hv
  have hη' : 0 ≤ η := (by positivity : 0 ≤ gradientCost / c / D).trans hη
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ hη')
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (maxRadius x))]

theorem CoarseSpin.ratio (u : CoarseSpin γ c M)
    (hγ : γ ∈ Set.Icc 0 betaC) (hc : 0 < c)
    (hz : maxRadius z ≤ M) (hd : 2 ≤ D) (hlog : log (2+(M:ℝ)) ≤ D)
    (hsep : D^2 * maxRadius x ≤ maxRadius z) (hη : gradientCost / c / D ≤ η) :
    |G γ (z-x) / G γ z - 1| ≤ η := by
  have h₁ : 4 * maxRadius x ≤ maxRadius z :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 2)).trans hsep
  apply ratio_of_log hγ hc (u z hz) hd h₁ _ hη
  have h₂ := (log_le_log (by positivity) (add_le_add_left
    (Nat.cast_le.mpr hz : (maxRadius z:ℝ) ≤ M) 2)).trans hlog
  have h₃ : (D:ℝ)^2 * maxRadius x ≤ maxRadius z := by exact_mod_cast hsep
  linarith only [mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ (D:ℝ)*maxRadius x by positivity),h₃]

/-- If log(2+s) ≥ C, then the C-th logarithmic power divided by
1+r is decreasing throughout r ≥ s. -/
theorem late_log_power {s r : ℝ} (hs : 0 ≤ s) (hr : s ≤ r)
    (hC : 0 ≤ C) (hL : C ≤ log (2+s)) :
    log (2+r)^C * (1+s) ≤ log (2+s)^C * (1+r) := by
  have hr₀ := hs.trans hr
  have hy : 0 < log (2+s) := log_pos (by linarith)
  have hx : log (2+s) ≤ log (2+r) := log_le_log (by positivity) (by linarith)
  have hx' := hy.trans_le hx
  have he := log_le_sub_one_of_pos (div_pos hx' hy)
  have hm : 1 ≤ log (2+r) / log (2+s) := (le_div_iff₀ hy).mpr (by rwa [one_mul])
  have h1 := (mul_le_mul_of_nonneg_left he hC).trans
    (mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hm))
  have h2 : C * log (log (2+r) / log (2+s)) ≤ log (2+r) - log (2+s) := by
    rw [mul_sub,mul_div_cancel₀ _ hy.ne',mul_one] at h1
    exact h1
  have h3 : (2+r)/(2+s) ≤ (1+r)/(1+s) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hr]
  rw [← log_div (by positivity) (by positivity)] at h2
  have h4 := h2.trans (log_le_log (by positivity) h3)
  have h5 := exp_le_exp.mpr h4
  rw [exp_log (by positivity),mul_comm C,← rpow_def_of_pos (div_pos hx' hy),
    div_rpow hx'.le hy.le] at h5
  rw [mul_comm (log (2+s)^C)]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp h5

/-- A distant label may lie arbitrarily far beyond the given outer
radius. Its lower bound is used at its actual position. -/
theorem ratio_far (hγ : γ ∈ Set.Icc 0 betaC) (hc : 0 < c)
    (hC : 0 ≤ C) (hL : C ≤ log (2+(M:ℝ)))
    (hz : M ≤ maxRadius z)
    (hp : c ≤ G γ z * (1+(maxRadius z:ℝ))^2 * log (2+(maxRadius z:ℝ))^C)
    (hD : 2 ≤ D) (hd : log (2+(M:ℝ))^C ≤ D)
    (hsep : D^2 * maxRadius x ≤ M) (hη : gradientCost / c / D ≤ η) :
    |G γ (z-x) / G γ z - 1| ≤ η := by
  have hx : 4 * maxRadius x ≤ maxRadius z :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD 2)).trans (hsep.trans hz)
  apply ratio_of_log hγ hc hp hD hx _ hη
  have hh := (late_log_power (Nat.cast_nonneg _) (Nat.cast_le.mpr hz) hC hL).trans
    (mul_le_mul_of_nonneg_right hd (by positivity))
  have hu : (D:ℝ)^2 * maxRadius x ≤ M := by exact_mod_cast hsep
  have hl := log_pos (show (1:ℝ) < 2+maxRadius z by linarith [Nat.cast_nonneg (α := ℝ) (maxRadius z)])
  have h₀ : 0 < (D:ℝ) := by exact_mod_cast show 0 < D by omega
  apply le_of_mul_le_mul_right _ h₀
  linarith only [mul_le_mul_of_nonneg_left
    (hu.trans (le_add_of_nonneg_left zero_le_one))
    (show 0 ≤ log (2+(maxRadius z:ℝ))^C by positivity),hh]

end
end IsingLattice
