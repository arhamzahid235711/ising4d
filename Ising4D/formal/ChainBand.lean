import Ising4D.formal.ChainMoment
import Ising4D.formal.BandBudget

/-!
# A spin budget sufficient for one insertion on every reduced graph

The mark weight and the terminal function are unaltered under reduction.
A weighted spin bound holds at the root and at every mark. With the
single-chain inequality available, that bound prices all moments of
the one supplemented cluster used by the insertion.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real
open scoped Classical

/-- One spin budget suffices for all graphs below the ambient strength.
The moment order is p+1. The terminal bound F need not equal one. -/
structure ChainBand (S : Finset Site) (o : Site) (a : S) (β γ B C T : ℝ)
    (b : MarkerBand S) (h : Site → ℝ) where
  geometry : BandGeometry S o a β B C b
  f : Site → ℝ
  H : ℝ
  F : ℝ
  δ : ℝ
  A : ℝ
  Q : ℝ
  p : ℕ
  terminal : TerminalControl γ o b.outer h f H F δ
  total : ∑ z ∈ b.sites, b.weight z ≤ A
  spins : ∀ x ∈ insert a b.sites, ∑ z ∈ b.sites, b.weight z * G γ (z.val-x.val) ≤ Q
  order : 36 * ((p+1:ℕ):ℝ)^2 * Q ≤ T

variable {S : Finset Site} {o : Site} {a : S} {β γ B C T : ℝ}
variable {D : bonds S → ℝ} {X : Set S} {b : MarkerBand S} {h : Site → ℝ}

theorem ChainBand.spin_nonneg (u : ChainBand S o a β γ B C T b h) (hγ : 0 ≤ γ) :
    0 ≤ u.Q := by
  apply le_trans _ (u.spins a (mem_insert_self _ _))
  exact sum_nonneg fun z hz => mul_nonneg (u.geometry.positive z hz) (G_nonneg hγ _)

theorem ChainBand.spin_row (u : ChainBand S o a β γ B C T b h)
    (hγ : 0 ≤ γ) (hD : ∀ e, 0 ≤ D e) (hub : ∀ e, D e ≤ γ)
    (x : S) (hx : x ∈ insert a b.sites) :
    ∑ z ∈ b.sites, b.weight z * correlation (spinGraph S) D (pair x z) ≤ u.Q := by
  apply le_trans _ (u.spins x hx)
  exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
    (spin_corr_le S D γ hD hγ hub x z) (u.geometry.positive z hz)

theorem ChainBand.weighted_row (u : ChainBand S o a β γ B C T b h)
    (hγ : 0 ≤ γ) (hD : ∀ e, 0 ≤ D e) (hub : ∀ e, D e ≤ γ)
    (z : S) (hz : z ∈ b.sites) :
    ∑ y, h y.val * correlation (spinGraph S) D (pair z y) ≤ u.F + u.δ := by
  have he := u.terminal.finite_le hγ S D hD hub ∅ z
    (by have := u.geometry.upper_bound z hz; omega)
  rw [terminalRow_eq_sum] at he
  simpa [terminalWeight] using he

/-- Insert the one imported coefficient inequality at precisely its
order and graph. No joint estimate or higher row is required. -/
def ChainBand.budget (u : ChainBand S o a β γ B C T b h)
    (D : bonds S → ℝ) (X : Set S) (hγ : 0 ≤ γ) (hD : ∀ e, 0 ≤ D e)
    (hub : ∀ e, D e ≤ γ)
    (hc : ChainEstimate (spinGraph S) D b.sites b.weight (u.p+1) a
      ((2*(u.p+1)+1).factorial : ℝ)) :
    BandBudget S o a β γ B C T D X b h where
  geometry := u.geometry
  f := u.f
  H := u.H
  F := u.F
  δ := u.δ
  A := u.A
  Q := u.Q
  U := chainMomentPrice (u.p+1) u.Q (u.F+u.δ)
  p := u.p
  terminal := u.terminal
  total := u.total
  short := u.spins a (mem_insert_self _ _)
  moment := markerMoment_price (spinGraph S) D b.sites b.weight X u.p a
    (fun y => h y.val) hD u.geometry.positive (fun _ => u.terminal.nonneg _)
    (u.spin_nonneg hγ) (add_nonneg (u.terminal.base_nonneg hγ) u.terminal.delta_nonneg)
    (u.spin_row hγ hD hub) (u.weighted_row hγ hD hub) hc

def ChainBand.charge (u : ChainBand S o a β γ B C T b h) : ℝ :=
  T * (u.F + u.δ) * (1/4:ℝ)^(u.p+1) +
    u.A * (hitExitFactor B C * crossingLog b.outer / (b.outer:ℝ)^2) * (u.F+u.δ) +
    T * ((u.F + u.δ) * gapError B C b.detector b.lower) +
    4 * bandCharge B C (u.F + u.δ) (nearCharge C u.H b.outer)
      u.A u.Q b.inner b.outer b.lower

theorem ChainBand.charge_le (u : ChainBand S o a β γ B C T b h)
    (D : bonds S → ℝ) (X : Set S) (hγ : 0 ≤ γ) (hD : ∀ e, 0 ≤ D e)
    (hub : ∀ e, D e ≤ γ)
    (hc : ChainEstimate (spinGraph S) D b.sites b.weight (u.p+1) a
      ((2*(u.p+1)+1).factorial : ℝ)) (hT : 0 < T) :
    (u.budget D X hγ hD hub hc).charge ≤ u.charge := by
  have hu := chain_cap_tail u.p hT (u.spin_nonneg hγ)
    (add_nonneg (u.terminal.base_nonneg hγ) u.terminal.delta_nonneg) u.order
  exact add_le_add_right (add_le_add_right (add_le_add_right hu _) _) _

end
end IsingLattice
