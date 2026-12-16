import Ising4D.formal.SpinGap
import Ising4D.formal.CJNSplit

/-!
# Finite annular comparison with the current hypotheses discharged

The coefficient comparison and weighted sum over paths are proved
for every finite graph with nonnegative couplings. All the remaining
series hypotheses concern homogeneous Ising spin functions and
explicit scalar inequalities. The inner terminal is χ⁻¹ of the full
lattice even when many bonds are absent.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real Filter
open scoped Classical

variable {m M m' : ℕ} {β γ B C β' B' C' η ε κ d U Z : ℝ} {h : Site → ℝ}

theorem chain_counts (S : Finset Site) (γ : ℝ) : ChainCounts S γ :=
  chains_of_coefficients S γ (fun D hD => CJN.coefficients (spinGraph S) D hD)

/-- Arbitrary non-product tests, including the realised terminal.
There is no hypothesis on the number of graph changes or on the
smaller source mass. The volume can be taken large before summing
over choices of reductions or tests at these fixed scales. -/
theorem joint_annulus (hγ : 0 ≤ γ) (hs : Summable (G γ)) (o : Site) (R : ℕ)
    (hh : ∀ y, 0 ≤ h y) (hk : 0 < κ) :
    ∀ᶠ S : Finset Site in atTop,
      ∀ (w : AnnularSeries S o m M β γ B C) (v : AnnularSeries S o m' M β' γ B' C'),
        w.r ≤ R → v.r ≤ R →
        ∀ (J L D : bonds S → ℝ) (X Y : Set S), TwoEnds S o m M γ J L D X Y →
          ∀ a b : S, SpinProfile w a h η ε → SpinProfile w a (fun _ => (chi γ)⁻¹) η ε →
            (∀ i < w.k, ∀ z ∈ (w.b i).sites, SpinProfile v z h η ε) →
            SpinProfile v b h η ε →
            SeriesRate w (κ+η) ε d U → SeriesRate v (κ+η) ε d U →
            ∀ Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ,
              (∀ y, PairObserves (insideCut S o m) (outsideCut S o M) (Ψ y)) →
              0 ≤ Z → (∀ y n l, |Ψ y n l| ≤ Z) →
              |terminalObserve (spinGraph S) D (X ∪ Y) a (fun y => h y.val)
                (fun y n => Ψ y n n) -
                terminalObserve (spinGraph S) J X a (fun _ => (chi γ)⁻¹)
                  (fun _ n => terminalObserve (spinGraph S) L Y b (fun y => h y.val)
                    (fun y l => Ψ y n l))| ≤ Z * (121 * U^4 * d) := by
  have hh' (_ : Site) : 0 ≤ (chi γ)⁻¹ :=
    inv_nonneg.mpr (zero_le_one.trans (chi_ge_one hγ hs))
  have ht := spin_gap_eventually (m := m) (M := M) (m' := m') (β := β) (β' := β')
    (B := B) (B' := B') (C := C) (C' := C') (η := η) (ε := ε) (d := d)
    (U := U) (Z := Z) hγ o R hh hh' hk
  exact ht.mono fun S hS => hS (chain_counts S γ)

end
end IsingLattice
