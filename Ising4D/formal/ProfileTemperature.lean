import Ising4D.formal.GibbsTangent
import Ising4D.formal.BondCovariance
import Ising4D.formal.Response
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Temperature comparison on a fixed finite graph

The profile u can have any nonnegative values, with no positive lower
bound. All estimates count only its support, through its total weight
and its weighted pair response. This allows the ambient volume to be
kept fixed when the outer couplings are cut.
-/

namespace IsingCurrent.Hellinger
noncomputable section
open CurrentSwitch Finset Real

variable {E V : Type*} [Fintype E] [DecidableEq V] [Fintype V]
variable (G : Bonds E V) (u : E → ℝ) (r : V → V → ℝ) {β γ : ℝ}

def profile (u : E → ℝ) (β : ℝ) (e : E) : ℝ := β * u e

omit [Fintype E] in
theorem profile_nonneg (hu : ∀ e, 0 ≤ u e) (hβ : 0 ≤ β) (e : E) :
    0 ≤ profile u β e := mul_nonneg hβ (hu e)

omit [Fintype E] in
theorem profile_le (hu : ∀ e, 0 ≤ u e) (hb : β ≤ γ) :
    profile u β ≤ profile u γ := fun e => mul_le_mul_of_nonneg_right hb (hu e)

def response (x y : V) : ℝ :=
  ∑ e, u e * (r (G.left e) x * r (G.right e) y + r (G.left e) y * r (G.right e) x)

theorem increment (hu : ∀ e, 0 ≤ u e) (hβ : 0 ≤ β) (hb : β ≤ γ)
    (hr : ∀ x y, correlation G (profile u γ) (pair x y) ≤ r x y) (x y : V) :
    correlation G (profile u γ) (pair x y) - correlation G (profile u β) (pair x y) ≤
      (γ - β) * response G u r x y := by
  rcases hb.eq_or_lt with rfl | hlt
  · simp
  let f := fun t => correlation G (profile u t) (pair x y)
  have hd (t : ℝ) (ht : β ≤ t) := twoPoint_hasDerivAt G u x y t (hβ.trans ht) hu
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hlt
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1.le).differentiableAt.differentiableWithinAt)
  have ht0 := profile_nonneg u hu (hβ.trans ht.1.le)
  have hr' (a b : V) : correlation G (profile u t) (pair a b) ≤ r a b :=
    (correlation_mono G _ _ _ ht0 (profile_le u hu ht.2.le)).trans (hr a b)
  have hd' (a b c d : V) :
      disconnection G (profile u t) a b c d ≤ r a b * r c d := by
    have h := interaction_add_disconnection G (profile u t) a b c d
    apply le_trans _ (mul_le_mul (hr' a b) (hr' c d) (correlation_nonneg G _ _ ht0)
      ((correlation_nonneg G _ _ ht0).trans (hr' a b)))
    linarith only [h,interaction_nonneg G _ a b c d ht0]
  rw [mul_comm]
  apply (div_le_iff₀ (sub_pos.mpr hlt)).mp
  change (f γ - f β) / (γ-β) ≤ _
  rw [← he,show deriv f t = _ from (hd t ht.1.le).deriv]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (add_le_add (hd' _ _ _ _) (hd' _ _ _ _)) (hu e)

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem root_gap (hβ : 0 ≤ β) (hg : 0 < γ) :
    (√γ - √β)^2 ≤ (γ - β)^2 / γ := by
  have he : γ - β = (√γ - √β) * (√γ + √β) := by
    rw [mul_comm, ← sq_sub_sq, sq_sqrt hg.le, sq_sqrt hβ]
  rw [he, mul_pow, le_div_iff₀ hg]
  exact mul_le_mul_of_nonneg_left
    ((sq_sqrt hg.le).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _)
      (le_add_of_nonneg_right (sqrt_nonneg β)) 2)) (sq_nonneg _)

theorem profile_ratio (hu : ∀ e, 0 ≤ u e) (hβ : 0 ≤ β) (hb : β ≤ γ) (hg : 0 < γ)
    (hr : ∀ x y, correlation G (profile u γ) (pair x y) ≤ r x y)
    {L N : ℝ} (hL : 0 ≤ L) (hN : ∑ e, u e ≤ N)
    (hR : ∀ e, u e ≠ 0 → response G u r (G.left e) (G.right e) ≤ L) :
    2 * (1 - ratio G (profile u β) (profile u γ)) ≤
      (γ - β)^2 * (L + γ⁻¹) * N := by
  let J := profile u β
  let K := profile u γ
  have hJ := profile_nonneg u hu hβ
  have hK := profile_nonneg u hu hg.le
  have hJK := profile_le u hu hb
  have hm := midpoint_bounds J K hJ hJK
  have ht := sub_nonneg.mpr hb
  apply (ratio_cost G J K hJ hK).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hN
    (show 0 ≤ (γ - β)^2 * (L + γ⁻¹) by positivity))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro e _
  by_cases he : u e = 0
  · simp [J,K,midpoint,profile,he]
  let A := pair (G.left e) (G.right e)
  have hi : correlation G K A - correlation G J A ≤ (γ - β) * L :=
    (increment G u r hu hβ hb hr _ _).trans (mul_le_mul_of_nonneg_left (hR e he) ht)
  have hm' : K e - midpoint J K e ≤ (γ - β) * u e := by
    rw [sub_mul]
    exact sub_le_sub_left (hm.1 e) (K e)
  have h₁ := mul_le_mul hm' hi (sub_nonneg.mpr (correlation_mono G J K A hJ hJK))
    (mul_nonneg ht (hu e))
  have h₂ : (√(K e) - √(J e))^2 * correlation G J A ≤ (γ - β)^2 / γ * u e := by
    refine (mul_le_of_le_one_right (sq_nonneg _) (correlation_le_one G J A hJ)).trans ?_
    dsimp only [K,J,profile]
    rw [sqrt_mul hg.le, sqrt_mul hβ, ← sub_mul, mul_pow, sq_sqrt (hu e)]
    exact mul_le_mul_of_nonneg_right (root_gap hβ hg) (hu e)
  apply (add_le_add h₁ h₂).trans_eq
  ring

theorem temperature_observe (hu : ∀ e, 0 ≤ u e) (hβ : 0 ≤ β) (hb : β ≤ γ) (hg : 0 < γ)
    (hr : ∀ x y, correlation G (profile u γ) (pair x y) ≤ r x y)
    {L N : ℝ} (hL : 0 ≤ L) (hN : ∑ e, u e ≤ N)
    (hR : ∀ e, u e ≠ 0 → response G u r (G.left e) (G.right e) ≤ L)
    (A : Bits V) {M d : ℝ} (hM : correlation G (profile u γ) A ≤ M)
    (hd : correlation G (profile u γ) A - correlation G (profile u β) A ≤ d)
    (F : Counts E → ℝ) (hF : ∀ n, |F n| ≤ 1) :
    |observe G (profile u β) A F - observe G (profile u γ) A F| ≤
      2 * √(M * (d + M * ((γ - β)^2 * (L + γ⁻¹) * N))) := by
  rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 2), ← sqrt_mul (sq_nonneg (2:ℝ))]
  apply le_sqrt_of_sq_le
  rw [sq_abs, show (2:ℝ)^2 = 4 by norm_num, ← mul_assoc]
  exact observe_sq_le G _ _ A (profile_nonneg u hu hβ) (profile_le u hu hb) hM
    (profile_ratio G u r hu hβ hb hg hr hL hN hR) hd F hF

end
end IsingCurrent.Hellinger
