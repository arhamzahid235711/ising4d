import Ising4D.formal.InnerSeries

/-!
# Joint annulus comparison for actual finite current measures

The terminal label belongs to the outside. The inside observes the
short current, with the original joint test kept intact. The exterior
root may change, without translating the site label. All three
measures are left in their actual mass units.

The inputs are finite row, spin, geometry and marker moment bounds,
with prices defined in the preceding files. No TV comparison enters
as a hypothesis. Establishing small prices uniformly at the required
scales is a separate problem.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset
open scoped Classical

variable {S : Finset Site} {o : Site} {m M m' : ℕ}
variable {β γ B C β' B' C' η ε ξ η' ε' ξ' ρ ρ' Z : ℝ}
variable {D J L : bonds S → ℝ} {X Y : Set S} {a b : S} {h hstar : Site → ℝ}
variable {w : AnnularSeries S o m M β γ B C} {v : AnnularSeries S o m' M β' γ B' C'}

/-- The three costs are the original expansion, moving all the long
arms, and recognising the short law. Only the third needs the final
exterior row. -/
def AnnularSeries.gapPrice (w : AnnularSeries S o m M β γ B C)
    (a : S) (η ε ξ η' ε' ξ' ρ ρ' R : ℝ) : ℝ :=
  w.expansionPrice η ε ξ + w.shortCharge a * (ρ + ρ') + R * w.innerPrice a η' ε' ξ'

/-- Finite version of (gap). The second series v is common to the
exterior comparisons only, and may have a larger starting radius.
The two comparisons involving the inside use the identical series w.
The functions h and hstar are fixed on the ambient lattice, with no
change of denominator on a depleted graph. -/
theorem finite_gap (q : TwoEnds S o m M γ J L D X Y)
    (p : FullProfile w a h η ε) (u : ReducedPrice w a h D (X ∪ Y) ξ)
    (p' : FullProfile w a hstar η' ε') (u' : ReducedPrice w a hstar J X ξ')
    (marks : ∀ i < w.k, ∀ z ∈ (w.b i).sites, ExteriorBudget v L Y z h ρ)
    (finish : ExteriorBudget v L Y b h ρ')
    (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ)
    (ht : ∀ y, PairObserves (insideCut S o m) (outsideCut S o M) (Ψ y))
    (hZ : 0 ≤ Z) (hb : ∀ y n l, |Ψ y n l| ≤ Z) :
    |terminalObserve (spinGraph S) D (X ∪ Y) a (fun y => h y.val) (fun y n => Ψ y n n) -
      terminalObserve (spinGraph S) J X a (fun y => hstar y.val)
        (fun _ n => terminalObserve (spinGraph S) L Y b (fun y => h y.val)
          (fun y l => Ψ y n l))| ≤
      Z * w.gapPrice a η ε ξ η' ε' ξ' ρ ρ'
        (terminalRow (spinGraph S) L Y b (fun y => h y.val)) := by
  let R := terminalRow (spinGraph S) L Y b (fun y => h y.val)
  let H := fun n => terminalObserve (spinGraph S) L Y b
    (fun y => h y.val) (fun y l => Ψ y n l)
  have hL (e) := (q.arms.nonneg e).trans (q.arms.outer e)
  have hr : 0 ≤ R := terminalRow_nonneg _ _ _ _ _ hL (fun _ => p.nonneg _)
  have hH (n) : |H n| ≤ R * Z :=
    terminalObserve_abs _ _ _ _ _ _ hL (fun _ => p.nonneg _) (fun y l => hb y n l)
  have hI : Observes (insideCut S o m) H := by
    intro n n' hn
    have he : (fun y l => Ψ y n l) = (fun y l => Ψ y n' l) :=
      funext fun y => funext fun l => ht y n l n' l hn (fun _ _ => rfl)
    unfold H
    rw [he]
  have hO (i : ℕ) (hi : i < w.k) (z : S) (hz : z ∈ (w.b i).sites) (n) :
      |terminalObserve (spinGraph S) L Y z (fun y => h y.val) (fun y l => Ψ y n l) -
        H n| ≤ Z * (ρ + ρ') :=
    (marks i hi z hz).move finish q (fun y l => Ψ y n l)
      (fun y l l' hl => ht y n l n l' (fun _ _ => rfl) hl) hZ (fun y l => hb y n l)
  have e₁ := p.expansion_error u q Ψ ht hZ hb
  have e₂ := w.inner_approx q a h p.nonneg Ψ H hb hH hO
  have e₃ := p'.inner u' q H hI (mul_nonneg hr hZ) hH
  rw [abs_sub_comm] at e₃
  have e₄ := (abs_sub_le _ _ _).trans (add_le_add e₁ e₂)
  apply ((abs_sub_le _ _ _).trans (add_le_add e₄ e₃)).trans_eq
  unfold AnnularSeries.gapPrice R
  ring

end
end IsingLattice
