import Ising4D.formal.MirrorEnergy

/-!
# Comparison of two-point functions across a reflection plane

The identity for the exchange energy puts a nonnegative coefficient in
front of the two-spin numerator of a zero-field ferromagnet. Summing over
all starting configurations removes the extra exchange bits. Invariance
under the whole reflection then gives the comparison, including points
on the mirror plane.
-/

namespace IsingCurrent.Mirror
noncomputable section
open CurrentSwitch Finset
variable {V E : Type*} (R : Mirror V) (G : Bonds E V)
  [Fintype E] [Fintype V] [DecidableEq V] {J : E → ℝ}

def diff (x : V) (σ : Bits V) : ℝ :=
  (sign (σ x) - sign (σ (R.reflect x))) / 2

omit [Fintype V] [DecidableEq V] in
theorem exchangeDiff (x : V) (σ η : Bits V) :
    R.diff x (R.swap (η+σ) σ) = R.oddPart σ x * sign (η (R.rep x)) := by
  simp only [diff, R.swap_sign, R.mid_reflect, R.oddPart_reflect, R.rep_reflect]
  ring

theorem exchangeSum_nonneg (hJ : ∀ e, 0 ≤ J e) (h : R.Symmetric G J)
    (ha : ∀ e, R.Allowed (G.left e) (G.right e)) (σ : Bits V)
    {x y : V} (hx : 0 ≤ R.height x) (hy : 0 ≤ R.height y) :
    0 ≤ ∑ η : Bits V, spinWeight G J (R.swap η σ) *
              (R.diff x (R.swap η σ) * R.diff y (R.swap η σ)) := by
  rw [← Equiv.sum_comp (Equiv.addRight σ)]
  let C := Real.exp (∑ e, R.fixedTerm G J σ e) * (R.oddPart σ x * R.oddPart σ y)
  let A := pair (R.rep x) (R.rep y)
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (R.oddPart_nonneg σ hx) (R.oddPart_nonneg σ hy))
  have hF : 0 ≤ spinSum (R.exchangeGraph G) (R.exchangeStrength G J σ) A := by
    rw [spinSum_eq]
    exact mul_nonneg (Nat.cast_nonneg _) (Z_nonneg _ _ _ (R.exchangeStrength_nonneg G hJ ha σ))
  refine (mul_nonneg hC hF).trans_eq ?_
  rw [spinSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  change C * (_ * character (pair _ _) η) = spinWeight G J (R.swap (η + σ) σ) *
    (R.diff x (R.swap (η + σ) σ) * R.diff y (R.swap (η + σ) σ))
  rw [character_pair, R.exchangeWeight G h, R.exchangeDiff, R.exchangeDiff]
  unfold C
  ring

theorem oddSum_nonneg (hJ : ∀ e, 0 ≤ J e) (h : R.Symmetric G J)
    (ha : ∀ e, R.Allowed (G.left e) (G.right e))
    {x y : V} (hx : 0 ≤ R.height x) (hy : 0 ≤ R.height y) :
    0 ≤ ∑ σ : Bits V, spinWeight G J σ * (R.diff x σ * R.diff y σ) := by
  let f := fun σ : Bits V => spinWeight G J σ * (R.diff x σ * R.diff y σ)
  have hp : 0 ≤ ∑ σ, ∑ η, f (R.swap η σ) :=
    sum_nonneg fun σ _ => R.exchangeSum_nonneg G hJ h ha σ hx hy
  rw [sum_comm] at hp
  have he (η : Bits V) : ∑ σ, f (R.swap η σ) = ∑ σ, f σ :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (R.swap_twice η)) f
  simp only [he, sum_const, card_univ, nsmul_eq_mul] at hp
  exact nonneg_of_mul_nonneg_right hp (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card (Bits V) : ℝ))

theorem reflect_pair (h : R.Symmetric G J) (x y : V) :
    spinSum G J (pair (R.reflect x) (R.reflect y)) = spinSum G J (pair x y) := by
  let r : Bits V → Bits V := fun σ => σ ∘ R.reflect
  have hr : Function.Involutive r := by
    intro σ
    funext v
    simp [r]
  refine Fintype.sum_equiv (Function.Involutive.toPerm _ hr) _ _ fun σ => ?_
  change spinWeight G J σ * character (pair _ _) σ =
    spinWeight G J (σ ∘ R.reflect) * character (pair _ _) (σ ∘ R.reflect)
  simp only [character_pair, spinWeight, h _, Function.comp_apply]

theorem comparison (hJ : ∀ e, 0 ≤ J e) (h : R.Symmetric G J)
    (ha : ∀ e, R.Allowed (G.left e) (G.right e))
    {x y : V} (hx : 0 ≤ R.height x) (hy : 0 ≤ R.height y) :
    correlation G J (pair x (R.reflect y)) ≤ correlation G J (pair x y) := by
  have hc : spinSum G J (pair x y) - spinSum G J (pair x (R.reflect y)) -
      spinSum G J (pair (R.reflect x) y) + spinSum G J (pair (R.reflect x) (R.reflect y)) =
      4 * ∑ σ, spinWeight G J σ * (R.diff x σ * R.diff y σ) := by
    simp only [spinSum, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [character_pair, diff]
    ring
  have ht := R.reflect_pair G h x (R.reflect y)
  rw [R.twice_apply] at ht
  rw [ht, R.reflect_pair G h x y] at hc
  rw [correlation_eq_spinSum, correlation_eq_spinSum]
  apply div_le_div_of_nonneg_right _ (spinPartition_pos G J).le
  linarith only [hc, R.oddSum_nonneg G hJ h ha hx hy]

end
end IsingCurrent.Mirror
