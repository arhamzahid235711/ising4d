import Ising4D.formal.PinDeficit

/-!
# A separate exterior radius for the signed pin deficit

The path test for extending a disconnection sees a shell *inside*
the detector. The disconnection price and the earlier holes keep
their own radii d and r. The shifted four-term loss below therefore
starts beyond the independent shell l.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent Price ConnectedHit Finset Filter Grid
open scoped Classical Topology

variable {β γ B I K ε ξ ζ δ α : ℝ} {l r d m M R N : ℕ} {c y : Site}

def PinRemainderAt (β ξ ζ δ : ℝ) (c y : Site) (R N d r l : ℕ) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ᶠ S : Finset Site in atTop,
    ∀ a b : S, a.val = c → b.val = y → ∀ z : S, admissible β ξ c y R N z.val →
      pinDeficit β z a b d r ≤ (ζ+u)*poleWeight β c y z.val + δ*lossWeight β c y l z.val

theorem PinRemainderAt.lower (h : PinRemainderAt β ξ ζ δ c y R N d r l)
    (p : PinProducts β m M ε ξ)
    (hβ : 0 < β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hε : 0 ≤ ε) (hξ : 0 < ξ) (hh : PathScales γ B I K r m)
    (hbg : β ≤ γ) (hd : d ≤ m) (hr : r+1 ≤ m) (hfar : 4*m ≤ R) (hM : M ≤ R)
    (hα : 16*β*(pinError I ξ K ε r m + ε) + ζ ≤ α) :
    UniformLower β ξ (w β d r) α δ c y R N l := by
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
