import Ising4D.formal.PriceStep
import Ising4D.formal.GlobalPrice

/-!
# Three steps at one temperature

No ratio of local quantities at different temperatures is used here.
The additive budget has the stronger scale θ/B. Keeping it separate
is what permits passage to a relative estimate for q.
-/

namespace IsingLattice

noncomputable section

open Charges Filter
open scoped Classical Topology

variable {γ θ : ℝ} {d₀ r₀ d₁ r₁ d₂ r₂ d₃ r₃ : ℕ}

theorem QStep.chain (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (h₀ : QStep γ d₁ d₀ θ) (h₁ : QStep γ d₂ d₁ θ) (h₂ : QStep γ d₃ d₂ θ)
    (ht : 0 ≤ θ) (hu : θ ≤ 1) (hb : θ^2 * infiniteBubble γ ≤ 1)
    (hq : 1 ≤ 16 * infiniteBubble γ * q γ)
    (e : Site) (he : l1 e = 1) {W : ℕ} (hW : d₀ ≤ W) :
    q γ ≤ qR γ e W ∧ qR γ e W ≤ (1 + 66*θ) * q γ := by
  refine ⟨qR_ge hγ hs e he W,(qR_antitone hγ hs e hW).trans ?_⟩
  have hB : 0 < infiniteBubble γ :=
    zero_lt_one.trans_le ((bubble_one _ (G_zero hγ) 0).trans
      ((G_sq_summable hγ hs).sum_le_tsum _ fun _ _ => sq_nonneg _))
  have hi : θ/infiniteBubble γ ≤ 16*θ*q γ := by
    rw [div_le_iff₀ hB]
    linarith only [mul_le_mul_of_nonneg_left hq ht]
  have hj : θ^2 ≤ 16*q γ := by
    apply (mul_le_mul_right hB).mp
    linarith only [hb,hq]
  have hv : qR γ e d₃ ≤ 1 := localQ_le_one hγ hs _ _
  have hv' : θ*qR γ e d₂ ≤ θ*q γ + θ^2 + 16*θ*q γ := by
    have hsmall := mul_le_of_le_one_left (div_nonneg ht hB.le) hu
    linarith only [mul_le_mul_of_nonneg_left (h₂ e he) ht,hsmall,hi,
      mul_le_mul_of_nonneg_left hv (sq_nonneg θ)]
  have hp : qR γ e d₁ ≤ 50*q γ := by
    have htq := mul_le_of_le_one_left (q_nonneg hγ) hu
    linarith only [h₁ e he,hv',hj,hi,htq]
  linarith only [h₀ e he,hi,mul_le_mul_of_nonneg_left hp ht]

def WStep (γ : ℝ) (d r d' r' : ℕ) (θ : ℝ) : Prop :=
  w γ d r - g γ ≤ θ * w γ d' r' + θ / infiniteBubble γ

theorem w_uniform (hγ : 0 ≤ γ) (hs : Summable (G γ)) (d r : ℕ) :
    0 ≤ w γ d r ∧ w γ d r ≤ 16*γ := by
  let μ := Cylinder.palmWeights hγ hs 0
  have hx (P : Finset Site) : |localPrice (U γ d) r P| ≤ 16*γ := by
    unfold localPrice
    rw [abs_of_nonneg (U_bounds hγ hs _ _).1]
    exact (U_bounds hγ hs _ _).2
  refine ⟨priceMean_nonneg hγ (fun F => (U_bounds hγ hs d F).1) r,?_⟩
  exact (μ.avg_le hx (g := fun _ => 16*γ) (N := |16*γ|) (fun _ => le_rfl)
    (fun P => (le_abs_self _).trans (hx P))).trans_eq (μ.avg_const _)

theorem WStep.twice (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (h₀ : WStep γ d₀ r₀ d₁ r₁ θ) (h₁ : WStep γ d₁ r₁ d₂ r₂ θ)
    (ht : 0 ≤ θ) (hu : θ ≤ 1) (hb : θ^2 * infiniteBubble γ ≤ 1)
    (hg : g γ ≤ 4 / infiniteBubble γ) :
    w γ d₀ r₀ ≤ (10 + 16*γ) / infiniteBubble γ := by
  have hB : 0 < infiniteBubble γ :=
    zero_lt_one.trans_le ((bubble_one _ (G_zero hγ) 0).trans
      ((G_sq_summable hγ hs).sum_le_tsum _ fun _ _ => sq_nonneg _))
  have hsmall := div_le_div_of_nonneg_right hu hB.le
  have hv := mul_le_mul_of_nonneg_left (w_uniform hγ hs d₂ r₂).2 (sq_nonneg θ)
  have hi : θ^2 * (16*γ) ≤ 16*γ / infiniteBubble γ := by
    rw [le_div_iff₀ hB]
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 16*γ by positivity)]
  have hj := mul_le_of_le_one_left (div_nonneg ht hB.le) hu
  have hk := mul_le_of_le_one_left (show 0 ≤ 4 / infiniteBubble γ by positivity) hu
  rw [add_div]
  unfold WStep at h₀ h₁
  linarith only [h₀,mul_le_mul_of_nonneg_left h₁ ht,hg,
    mul_le_mul_of_nonneg_left hg ht,hsmall,hv,hi,hj,hk,
    show 10 / infiniteBubble γ = 2*(4/infiniteBubble γ + 1/infiniteBubble γ) by ring]

theorem WStep.chain (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (h₀ : WStep γ d₀ r₀ d₁ r₁ θ) (h₁ : WStep γ d₁ r₁ d₂ r₂ θ)
    (h₂ : WStep γ d₂ r₂ d₃ r₃ θ)
    (ht : 0 ≤ θ) (hu : θ ≤ 1) (hb : θ^2 * infiniteBubble γ ≤ 1)
    (hg : g γ ≤ 4 / infiniteBubble γ)
    (hupper : g γ ≤ w γ d₀ r₀ + θ / infiniteBubble γ) :
    w γ d₀ r₀ ≤ (10 + 16*γ) / infiniteBubble γ ∧
    |w γ d₀ r₀ - g γ| ≤ (11 + 16*γ) * θ / infiniteBubble γ := by
  have hB : 0 ≤ infiniteBubble γ := tsum_nonneg fun _ => sq_nonneg _
  have hv := h₁.twice hγ hs h₂ ht hu hb hg
  refine ⟨h₀.twice hγ hs h₁ ht hu hb hg,abs_le.mpr ⟨?_,?_⟩⟩
  · have h : θ ≤ (11 + 16*γ)*θ :=
      le_mul_of_one_le_left ht (by linarith)
    linarith only [hupper,div_le_div_of_nonneg_right h hB]
  · unfold WStep at h₀
    exact h₀.trans ((add_le_add (mul_le_mul_of_nonneg_left hv ht) le_rfl).trans_eq (by ring))

end
end IsingLattice
