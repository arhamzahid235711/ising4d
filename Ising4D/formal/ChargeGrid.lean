import Ising4D.formal.ChargeAnnulus
import Ising4D.formal.GridPlan
import Ising4D.formal.PoleRetained

/-!
# Ordered upper estimates from two finite grids

The grid contains scalar costs, the common spin bounds, and the
separations for two series. The same grid controls all displacements
retained by PoleRetained, including endpoints much farther than M.
No profiles for currents, depleted graphs or random marks are assumed.
-/

namespace IsingLattice.Charges
noncomputable section

open Filter Finset Real
open scoped Classical

/-- The remote terminal has G(x)(1+|x|)² ≥ ξ. The parameter e absorbs
this weakening at large |x| without degrading the common lower bound c
on the window of annular marks. -/
structure PriceGrid (β : ℝ) (d r M : ℕ) (τ ξ : ℝ) where
  β₀ : ℝ
  B : ℝ
  C : ℝ
  c : ℝ
  H : ℝ
  η : ℝ
  ε : ℝ
  κ : ℝ
  ρ : ℝ
  Z : ℝ
  e : ℝ
  D : ℕ
  k : ℕ
  m : ℕ
  n : ℕ
  base : 0 < β₀
  warm : β₀ ≤ β
  localGap : GapScale betaC B C d r
  localRoom : r+1 ≤ m
  start : Grid.Mesh β B C c D m M k
  middle : Grid.level D m k ≤ n
  finish : Grid.Mesh β B C c D n M k
  costs : Grid.Plan B C c H η ε κ ρ Z D M k
  tolerance : 0 < κ
  weight : (chi β)⁻¹ ≤ H
  exponent : 0 ≤ e
  enough : e ≤ log (2+(M:ℝ))
  room : log (2+(M:ℝ))^e ≤ D
  threshold : c ≤ ξ*log (2+(M:ℝ))^e
  budget : trialError β β₀ B C d r ρ Z ≤ τ

variable {β I ξ τ : ℝ} {a x : Site} {d r M R N L W D P n : ℕ}

theorem PriceGrid.xi_pos (g : PriceGrid β d r M τ ξ) : 0 < ξ := by
  have hl : 0 ≤ log (2+(M:ℝ)) := g.exponent.trans g.enough
  by_contra! h
  exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg hl g.e)))
    (g.start.positive.trans_le g.threshold)

theorem PriceGrid.terminal (g : PriceGrid β d r M τ ξ) (hR : M ≤ R)
    (hx : eligible β ξ R N x) :
    UniformTerminal β 0 (Grid.level g.D g.n g.k) (remote β x) g.H g.η := by
  have hy : M ≤ maxRadius (x-0) := by
    rw [sub_zero]
    exact hR.trans (le_of_not_ge (fun h => (mem_sdiff.mp hx.1).2 (maxRadius_le.mp h)))
  rw [remote_eq]
  apply UniformTerminal.far g.start.temperature g.start.positive g.exponent g.enough hy _
    (by have := g.start.step; omega) g.room g.finish.room
    ((g.finish.pos _).trans_le g.finish.end_le) g.costs.ratio g.costs.weight
  rw [sub_zero] at hy ⊢
  have hl : 0 ≤ log (2+(M:ℝ)) := g.exponent.trans g.enough
  refine g.threshold.trans (mul_le_mul hx.2 ?_ (Real.rpow_nonneg hl _)
    (g.xi_pos.le.trans hx.2))
  apply Real.rpow_le_rpow hl _ g.exponent
  exact Real.log_le_log (by positivity) (add_le_add_left (by exact_mod_cast hy) _)

theorem PriceGrid.profiles (g : PriceGrid β d r M τ ξ) (hs : Summable (G β))
    (hR : M ≤ R) (hx : eligible β ξ R N x) :
    PriceProfiles β x g.m g.n M (Grid.level g.D g.n g.k) g.κ g.η g.ε g.ρ g.Z := by
  have hη : 0 ≤ g.η := (div_nonneg (div_nonneg gradientCost_pos.le g.start.positive.le)
    (Nat.cast_nonneg g.D)).trans g.costs.ratio
  have tt : UniformTerminal β 0 (Grid.level g.D g.n g.k) (star β) g.H g.η := by
    unfold star
    simpa only [one_div] using UniformTerminal.constant g.start.temperature.1 hs
      0 (Grid.level g.D g.n g.k) g.weight hη
  filter_upwards [g.costs.profiles g.start g.finish g.middle (g.terminal hR hx) tt]
    with S hS u p hu hp
  have hua : radiusAt S 0 u ≤ g.m := by
    simpa only [radiusAt,sub_zero] using (maxRadius_le_l1 u.val).trans (hu.trans g.start.start)
  have hpb : radiusAt S 0 p ≤ g.n := by simp [radiusAt,hp]
  exact ⟨betaC,g.B,g.C,betaC,g.B,g.C,hS u p hua hpb⟩

theorem PriceGrid.upper (g : PriceGrid β d r M τ ξ) (hs : Summable (G β))
    (hR : M ≤ R) (hx : eligible β ξ R N x) :
    ChargeUpper β x r (priced β d τ) :=
  chargeUpper_of_profiles g.localGap g.base g.warm g.start.temperature.2 hs
    (eligible_ne hx) g.localRoom g.tolerance (g.profiles hs hR hx) g.budget

theorem PriceGrid.retained (g : PriceGrid β d r M τ ξ) (hs : Summable (G β))
    (hir : InfraredMajorant β I) (hR : M ≤ R)
    (hp : 0 < P) (ha : R+P < maxRadius a) (hd : 0 < D) (hr : r ≤ W)
    (hl : L + D ≤ W) (ha' : a ∈ box L)
    (hN : 0 < N) (hn : N ≤ 2^n) :
    Retained β a (kept β ξ a R N W r) (radialBand R N) (priced β d τ) r L R (W+r)
      (discardCost β I ξ R P N W r D n) :=
  retained_of_upper g.start.temperature.1 hs hir hp ha hd hr hl ha' hN hn g.xi_pos.le
    (fun _ => g.upper hs hR)

end
end IsingLattice.Charges
