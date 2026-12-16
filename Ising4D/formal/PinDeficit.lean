import Ising4D.formal.PinIdentity
import Ising4D.formal.PinAssembly

/-!
# The signed deficit that suffices for a uniform retained lower bound

The only limiting operations here fix the two radii and the outer
cutoff N first. The set of candidate marks is then finite. Hence
neither a uniform thermodynamic convergence rate nor a lower estimate
on a finite-volume depleted row is required.
-/

namespace IsingLattice.Charges
noncomputable section

open IsingCurrent Price ConnectedHit Finset Filter Grid
open scoped Classical Topology

variable {S : Finset Site} {β γ B I K ε ξ ζ δ α u : ℝ} {r d m M R N : ℕ}
  {z a b : S} {c y v : Site}

def PinProducts (β : ℝ) (m M : ℕ) (ε ξ : ℝ) : Prop :=
  ∀ o y : Site, M ≤ maxRadius (y-o) → adequate β ξ (y-o) →
    Comparison β o (fixedWeight β o y) m m M ε

def PinRemainder (β ξ ζ δ : ℝ) (c y : Site) (R N d r : ℕ) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ᶠ S : Finset Site in atTop,
    ∀ a b : S, a.val = c → b.val = y → ∀ z : S, admissible β ξ c y R N z.val →
      pinDeficit β z a b d r ≤ (ζ+u)*poleWeight β c y z.val + δ*lossWeight β c y r z.val

theorem PinProducts.family (h : PinProducts β m M ε ξ) : PinFamily β m M ε ξ :=
  fun o c hc ha => pin_at_of_comparison (h o c hc ha)

theorem pinDebt_eq (β : ℝ) (a z : S) :
    pinDebt β z a = 1 - finiteCorr S β (pair z.val a.val) / G β (a.val-z.val) := by
  rw [pinDebt,finiteCorr_embed_pair]
  simp [amount,Ordered.row,remaining_empty,atPin,pin,ite_mul,inv_mul_eq_div]

theorem pinDebt_small (hβ : 0 ≤ β) (hξ : 0 < ξ) (h : adequate β ξ (c-v)) (hu : 0 < u) :
    ∀ᶠ S : Finset Site in atTop, ∀ z a : S, z.val = v → a.val = c → pinDebt β z a ≤ u := by
  have ht := (finiteCorr_tendsto hβ (pair v c)).div_const (G β (c-v))
  rw [freeCorr_pair hβ,div_self (pin_positive hξ h).ne'] at ht
  filter_upwards [ht.eventually_const_lt (show 1-u < 1 by linarith)] with S hS z a hz ha
  rw [pinDebt_eq,hz,ha]
  linarith only [hS]

theorem PinProducts.fixed (p : PinProducts β m M ε ξ)
    (hβ : 0 < β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hε : 0 ≤ ε) (hξ : 0 < ξ) (hh : PathScales γ B I K r m)
    (hbg : β ≤ γ) (hd : d ≤ m) (hr : r+1 ≤ m) (hfar : 4*m ≤ R) (hM : M ≤ R)
    (hc : admissible β ξ c y R N v) (hu : 0 < u) :
    ∀ᶠ S : Finset Site in atTop, ∀ z a b : S, z.val = v → a.val = c → b.val = y →
      markPrice β S z d r ≤ Ordered.integral (pinVisit β z a) (pinLocal β z b d r) +
        (16*β*(pinError I ξ K ε r m + ε) + u) := by
  have hdist {x : Site} (hx : eligible β ξ R N x) : M ≤ maxRadius x :=
    hM.trans (le_of_not_ge (fun h => (mem_sdiff.mp hx.1).2 (maxRadius_le.mp h)))
  have h₁ := p v c (hdist hc.1) hc.1.2
  have h₂ := p v y (hdist hc.2) hc.2.2
  have hp : 0 < u/(32*β) := by positivity
  filter_upwards [pin_at_of_comparison h₁,signedPin_of_comparison hβ.le hs hε h₂,
    pinDebt_small hβ.le hξ hc.1.2 hp,pinDebt_small hβ.le hξ hc.2.2 hp]
    with S he hf hx hy z a b hz ha hb
  subst v c y
  refine (pin_lower hβ hs hir hε hξ hh hbg hd hr hfar he hf hc.1 hc.2).trans ?_
  refine add_le_add le_rfl ?_
  have hp' : 0 < 32*β := by positivity
  linarith only [(le_div_iff₀ hp').mp (hx z a rfl rfl),(le_div_iff₀ hp').mp (hy z b rfl rfl)]

theorem PinRemainder.lower (h : PinRemainder β ξ ζ δ c y R N d r)
    (p : PinProducts β m M ε ξ)
    (hβ : 0 < β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hε : 0 ≤ ε) (hξ : 0 < ξ) (hh : PathScales γ B I K r m)
    (hbg : β ≤ γ) (hd : d ≤ m) (hr : r+1 ≤ m) (hfar : 4*m ≤ R) (hM : M ≤ R)
    (hα : 16*β*(pinError I ξ K ε r m + ε) + ζ ≤ α) :
    UniformLower β ξ (w β d r) α δ c y R N r := by
  intro u hu
  have hu' := show 0 < u/3 by positivity
  let A := box (maxRadius c + N)
  let U := {v ∈ A | admissible β ξ c y R N v}
  have hv := (eventually_all_finset U).mpr (fun v hv =>
    p.fixed hβ hs hir hε hξ hh hbg hd hr hfar hM (mem_filter.mp hv).2 hu')
  filter_upwards [hv,h (u/3) hu',markPrice_eventually hβ.le hs d r A hu']
    with S hS hD hW a b ha hb z hz
  have hl := hS z.val (mem_filter.mpr ⟨hz.in_box,hz⟩) z a b rfl ha hb
  have ht := hD a b ha hb z hz
  have hm := (abs_le.mp (hW z hz.in_box)).1
  subst c y
  rw [pinDeficit_eq hβ.le hξ hz] at ht
  let p₀ := poleWeight β a.val b.val z.val
  have hp : 0 ≤ p₀ := pole_nonneg hβ.le _ _ _
  have hr' : w β d r ≤ Ordered.integral (pinVisit β z a) (pinLocal β z b d r)
      + α - ζ + (u/3+u/3) := by linarith only [hα,hm,hl]
  unfold LowerMark
  linarith only [mul_le_mul_of_nonneg_right hr' hp,ht]

end
end IsingLattice.Charges
