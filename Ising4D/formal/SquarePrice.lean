import Ising4D.formal.SquareCost

/-!
# The ordinary hit square on the physical lattice

No undeclared decay inputs. Every selected arm is supplemented and
has the original Gibbs weight 1/χ. The estimate is simultaneous in
the two roots and all temperatures in the physical window.
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

open Finset

theorem square_comparison : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    ∀ a b : Site, radius 350 t ≤ maxRadius (a-b) →
    second (ordinaryLaw (betaC-s) a) (ordinaryLaw (betaC-s) b) ≤ sqTotal K t s := by
  obtain ⟨_,henv⟩ := sharp_envelope_lattice
  obtain ⟨A,hA,hp⟩ := uniform_pathScales henv irCost_pos.le Sliding.infrared
  refine ⟨A,hA.le,?_⟩
  filter_upwards [square_scales,square_inputs,price_region] with t h hu hr s hs a b ha
  have h₀ := hr s hs
  obtain ⟨hβ,ht,hg⟩ := h₀.cut.subcritical
  obtain ⟨hpin,hstar⟩ := hu s hs
  have h₁ := h₀.poles (a-b) ha
  have h₂ : MarkRegion (threshold s) a b (sqRadius t) (radius 351 t)
      (farRadius s) (binCount s) :=
    ⟨h₁.threshold,h₁.inner,h₁.gap,h₁.outer,h₁.cover,
      by simpa only [sub_zero] using h₁.apart,by simpa only [sub_zero] using h₁.twice⟩
  have hd : sqEnd t < 2*sqEnd t := by have := h.end_pos; omega
  have hD : 2*(2*sqEnd t) ≤ sqClear t := by have := h.clear; omega
  have hl : sqLow t ≤ sqTest t := by have := h.test; omega
  exact h₂.second_path hβ hg ht (Sliding.infrared_at hβ ht) (threshold_pos h₀.cut.pos)
    (sqPrice_pos t) hd hD h.room hpin hstar hA.le (hp _ _ h.low_pos hl) hl

theorem second_price_all : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    ∀ a b : Site, radius 350 t ≤ maxRadius (a-b) →
    second (ordinaryLaw (betaC-s) a) (ordinaryLaw (betaC-s) b) ≤ K * budget t s := by
  obtain ⟨A,hA,hg⟩ := square_comparison
  obtain ⟨C,hC,hc⟩ := square_cost hA
  refine ⟨C,hC,?_⟩
  filter_upwards [hg,hc] with t h₁ h₂ s hs a b ha
  exact (h₁ s hs a b ha).trans (h₂ s hs)

theorem second_price : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    ∀ a b : Site, radius 350 t ≤ maxRadius (a-b) → maxRadius (a-b) ≤ 2*radius 350 t →
    second (ordinaryLaw (betaC-s) a) (ordinaryLaw (betaC-s) b) ≤ K * budget t s := by
  obtain ⟨K,hK,h⟩ := second_price_all
  exact ⟨K,hK,h.mono fun _ ht s hs a b ha _ => ht s hs a b ha⟩

/-- All six terms used to control a deletion inside a random root component.
No comparison of arbitrary tests on the Palm law is assumed. -/
theorem six_price : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    ∀ a b : Site, Separated t a b →
      let A := ordinaryLaw (betaC-s) a
      let Y := ordinaryLaw (betaC-s) b
      let O := ordinaryLaw (betaC-s) 0
      total A Y O + 3*second A O + 3*second Y O ≤ K * budget t s ∧
      second A Y ≤ K * budget t s := by
  obtain ⟨K,hK,h⟩ := second_price_all
  refine ⟨12*K,by positivity,?_⟩
  filter_upwards [h] with t ht s hs a b ha
  have h₁ := (ha a (by simp)).1
  have h₂ := (ha b (by simp)).1
  have h₃ := (ha (a-b) (by simp)).1
  have ab := ht s hs a b h₃
  have ba := ht s hs b a (by rwa [maxRadius_symm])
  have ao := ht s hs a 0 (by rwa [sub_zero])
  have bo := ht s hs b 0 (by rwa [sub_zero])
  have oa := ht s hs 0 a (by rwa [maxRadius_symm,sub_zero])
  have ob := ht s hs 0 b (by rwa [maxRadius_symm,sub_zero])
  constructor
  · dsimp only [total]
    linarith only [ab,ba,ao,bo,oa,ob]
  · have h₄ : 0 ≤ K * budget t s := by unfold budget; positivity
    linarith only [ab,h₄]

end
end IsingLattice.Thermal.Physical
