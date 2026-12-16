import Ising4D.formal.RateMark

/-!
# One ordinary encounter and the ordered surviving mass

The ordinary encounter is recovered from the two separate ordered
upper bounds and the matching interaction lower bound. The same
coefficient and errors are used in the three-price comparison.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Charges Narrow PalmEstimate Finset Depleted Loss
open scoped Topology Classical

variable {t s K H ε δ : ℝ} {a b : Site}

def survivor (t s : ℝ) (a b : Site) :=
  mean (palmLaw (betaC-s) 0) (fun P =>
    freeApart (betaC-s) a b (retain 0 ↑(box (radius 330 t)) P))

def secondAt (s : ℝ) (a b : Site) :=
  second (ordinaryLaw (betaC-s) a) (ordinaryLaw (betaC-s) b)

def totalAt (s : ℝ) (a b : Site) :=
  total (ordinaryLaw (betaC-s) a) (ordinaryLaw (betaC-s) b) (ordinaryLaw (betaC-s) 0)

structure RawPrice (t s : ℝ) (a b : Site) (ε δ : ℝ) : Prop where
  lo : windowLoss t s - δ ≤ freeInteraction (betaC-s) a b ∅
  hi : freeInteraction (betaC-s) a b ∅ ≤ windowLoss t s + ε +
    (G (betaC-s) (a-b) + secondAt s a b) / 2
  survive_lo : -(3*ε + (G (betaC-s) (a-b) + secondAt s a b) / 2) ≤
    survivor t s a b - (1 - 3*windowLoss t s)
  survive_hi : survivor t s a b - (1 - 3*windowLoss t s) ≤
    4*ε + 5*δ + G (betaC-s) a + G (betaC-s) b + totalAt s a b +
      3*secondAt s a 0 + 3*secondAt s b 0

theorem RateGrid.raw (g : RateGrid t s) (hr : PriceRegion t s) (ht : PriceTime t s)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (h : Separated t a b)
    (hp : PathScales betaC 2 irCost H (radius 385 t) (radius 375 t))
    (he : GapScale betaC 2 irCost (radius 363 t) (radius 360 t))
    (hl : ∀ z ∈ ({a,b,a-b} : Finset Site), WindowLower K t s z 0) :
    RawPrice t s a b (upperCost g H) (lowerCost K t s) := by
  have hβ := hr.cut.subcritical
  have hir : InfraredMajorant (betaC-s) irCost := Sliding.infrared_at hβ.1 hβ.2.1
  have hp' : PathScales betaC g.grid.B g.grid.C H (radius 385 t) g.grid.m := by
    rw [g.row,g.ir,g.inner]
    exact hp
  have he' : GapScale betaC g.grid.B g.grid.C (radius 363 t) (radius 360 t) := by
    rw [g.row,g.ir]
    exact he
  have hw := hr.price_nonneg
  have hx := ht.valid.pos
  have hb := zero_lt_one.trans_le ht.large
  have hC : 0 < T t ^ 6 := by positivity
  have hα : 0 ≤ meanAlpha (K+markSlack) t := by
    have := markSlack_pos
    unfold meanAlpha
    positivity
  have hδ : 0 ≤ meanDelta K t := by unfold meanDelta; positivity
  have hm := g.grid.palm hβ.2.2 hp' hH hr.mesh he' (farRadius s)
  have hz := hr.roots h (a-b) (by simp)
  have hq := hz.2
  have hu := g.grid.upper_ordered hβ.2.2 hir hr.outer hq.gap
    (a := a-b) (by simpa only [sub_zero] using hq.apart) hr.sizes hr.room hr.space hz.1
    hq.outer hq.cover hr.start hr.finish hC hm (windowPrice t s) (B t)
  have h₁ := interaction_of_ordered hβ.1 hβ.2.2 a b hu.1 hu.2.1
  have h₂ := hq.interaction_lower g.grid.start.temperature hβ.2.2 hir
    (by rw [sub_zero]; exact hz.1) (by have := hq.inner; have := hr.start; omega) hr.large hr.end_le
    hw hα hδ (hl (a-b) (by simp)) (B t)
  have hs := interaction_shift hβ.1 hβ.2.2 (a-b) 0 b
  rw [sub_add_cancel,zero_add] at hs
  rw [← hs] at h₂
  have h₃ := g.grid.three hβ.2.2 hir hp' hH hr.mesh he' hr.outer hr.sizes hr.room hr.space
    hr.start hr.finish hr.large hr.end_le hC hw hα hδ a b (B t) (hr.roots h) hl
  dsimp only at h₃
  rw [hr.restore] at h₃
  exact ⟨h₂,h₁,h₃.1,h₃.2⟩

end
end IsingLattice.Thermal.Physical
