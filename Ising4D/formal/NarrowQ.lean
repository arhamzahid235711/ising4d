import Ising4D.formal.NarrowStep
import Ising4D.formal.PriceNarrow

/-!
# Quantitative local disconnection on the original free lattice

Every fixed positive offset below half the thermal clock is allowed.
The conclusion is simultaneous in all eight root displacements and
every larger integer window. The proof uses the susceptibility rough
bounds and reciprocal lower tail, with no spatial amplitude input.
-/

namespace IsingLattice.Narrow

noncomputable section

open Filter Real Thermal PalmEstimate
open scoped Topology

variable {γ a C C' : ℝ} {d W : ℕ}

theorem step_mono (hγ : 0 ≤ γ) (h : QStep γ d W C) (hle : C ≤ C') :
    QStep γ d W C' := by
  intro e he
  refine (h e he).trans (add_le_add (mul_le_mul_of_nonneg_right hle
    (localQ_nonneg hγ _ _)) ?_)
  exact div_le_div_of_nonneg_right hle (tsum_nonneg fun _ => sq_nonneg _)

theorem narrow_q (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ W : ℕ, radius a t ≤ W →
      ∀ e : Site, l1 e = 1 →
        q (betaC-t) ≤ qR (betaC-t) e W ∧
        qR (betaC-t) e W ≤ (1+K*T t ^ (-(99:ℝ)/100)) * q (betaC-t) := by
  obtain ⟨K₀,hK₀,h₀⟩ := step ha
  obtain ⟨K₁,_,h₁⟩ := step (show 0 < a+20 by linarith)
  obtain ⟨K₂,_,h₂⟩ := step (show 0 < a+20+20 by linarith)
  let K := max K₀ (max K₁ K₂)
  have hK : 0 < K := zero_lt_one.trans_le (hK₀.trans (le_max_left _ _))
  have hk : Tendsto (fun t => K*relative t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using relative_zero.const_mul K
  refine ⟨66*K,by positivity,?_⟩
  filter_upwards [CutoffRange.eventually,h₀,h₁,h₂,relative_square K,
    hk.eventually_lt_const zero_lt_one,bubble_q_lower Sliding.infrared]
    with t ht h0 h1 h2 hsq hu hq W hW e he
  obtain ⟨hγ,_,hs⟩ := ht.subcritical
  have hw : 0 ≤ relative t := by have := ht.pos; unfold relative width; positivity
  have hle {x : ℝ} (hx : x ≤ K) := mul_le_mul_of_nonneg_right hx hw
  have ha₀ := step_mono hγ h0 (hle (le_max_left _ _))
  have ha₁ := step_mono hγ h1 (hle ((le_max_left _ _).trans (le_max_right _ _)))
  have ha₂ := step_mono hγ h2 (hle ((le_max_right _ _).trans (le_max_right _ _)))
  rw [← relative_eq ht.pos,mul_assoc]
  exact ha₀.chain hγ hs ha₁ ha₂ (mul_nonneg hK.le hw) hu.le hsq hq e he hW

theorem narrow_cut (ha : 0 < a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ W : ℕ, radius a t ≤ W →
      ∀ ε : ℝ, K*T t ^ (-(99:ℝ)/100) ≤ ε →
        ∀ e : Site, l1 e = 1 → qR (betaC-t) e W ≤ (1+ε/2)*q (betaC-t) := by
  obtain ⟨K,hK,h⟩ := narrow_q ha
  refine ⟨max 1 (2*K),le_max_left _ _,?_⟩
  filter_upwards [h,CutoffRange.eventually] with t hh ht W hW ε he e hd
  have hw := mul_le_mul_of_nonneg_right (le_max_right 1 (2*K))
    (rpow_nonneg ht.pos.le (-(99:ℝ)/100))
  exact (hh W hW e hd).2.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (by linarith only [he,hw])) (q_nonneg ht.subcritical.1))

end
end IsingLattice.Narrow
