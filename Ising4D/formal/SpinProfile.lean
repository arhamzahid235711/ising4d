import Ising4D.formal.ChainBand
import Ising4D.formal.ProfileRows

/-!
# The homogeneous inputs to the annulus comparison

On the current side we display the weighted all-mark chain bound
explicitly. The other inputs now concern only homogeneous spins,
terminal weights, and geometry. A single charge bound covers every
reduced graph, including the price of earlier supplements.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real Filter
open scoped Classical

/-- The independent chain obligation for the graph in this volume. -/
def ChainCounts (S : Finset Site) (γ : ℝ) : Prop :=
  ∀ D : bonds S → ℝ, (∀ e, 0 ≤ D e) → (∀ e, D e ≤ γ) →
    ∀ (P : Finset S) (w : S → ℝ), (∀ z ∈ P, 0 ≤ w z) → ∀ (p : ℕ) (a : S),
      ChainEstimate (spinGraph S) D P w (p+1) a ((2*(p+1)+1).factorial : ℝ)

variable {S : Finset Site} {o : Site} {m M : ℕ} {β γ B C η ε κ : ℝ}
variable {a : S} {h : Site → ℝ}

/-- No moment, finite row or current comparison enters these data.
The point estimate is also used for targets in the first band. -/
structure SpinProfile (w : AnnularSeries S o m M β γ B C)
    (a : S) (h : Site → ℝ) (η ε : ℝ) : Prop where
  nonempty : 0 < w.k
  nonneg : ∀ y, 0 ≤ h y
  row_error : 0 ≤ η
  price_nonneg : 0 ≤ ε
  point : ∀ i < w.k, ∀ z ∈ (w.b i).sites,
    |G γ (z.val-a.val) / G γ (z.val-o) - 1| ≤ η
  priced : ∀ i < w.k, ∀ v ∈ laterRules γ o h w.b w.k (i+1),
    ∃ u : ChainBand S o a β γ B C w.T (w.b i) v,
      u.charge + (i:ℝ) * gapError B C w.r M * (u.Q * (u.F + u.δ)) ≤ ε ∧
        |u.f o - 1| + u.δ ≤ η

variable {w : AnnularSeries S o m M β γ B C}

theorem SpinProfile.ambient (p : SpinProfile w a h η ε) (hc : ChainCounts S γ) :
    AmbientProfile w a h η ε := by
  refine ⟨p.nonempty,p.nonneg,p.row_error,p.price_nonneg,p.point,?_⟩
  intro i hi v hv
  obtain ⟨u,hu,hf⟩ := p.priced i hi v hv
  have he := hc (fun _ => γ) (fun _ => w.strength) (fun _ => le_rfl)
    _ _ (w.positive i hi) u.p a
  refine ⟨u.budget (fun _ => γ) ∅ w.strength (fun _ => w.strength) (fun _ => le_rfl) he,?_,hf⟩
  apply (u.charge_le _ _ _ _ _ he w.cap).trans
  apply le_trans _ hu
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) w.cuts.outer.error_nonneg)
    (mul_nonneg (u.spin_nonneg w.strength)
      (add_nonneg (u.terminal.base_nonneg w.strength) u.terminal.delta_nonneg)))

theorem SpinProfile.full (p : SpinProfile w a h η ε) (hc : ChainCounts S γ)
    (hk : 0 ≤ κ) (ht : RowTolerance S γ o w.r h κ) :
    FullProfile w a h (κ + η) ε :=
  (p.ambient hc).full hk ht

theorem SpinProfile.reduced (p : SpinProfile w a h η ε) (hc : ChainCounts S γ)
    (D : bonds S → ℝ) (X : Set S) (hD : ∀ e, 0 ≤ D e) (hub : ∀ e, D e ≤ γ) :
    ReducedPrice w a h D X ε := by
  intro i hi
  obtain ⟨u,hu,_⟩ := p.priced i hi h (Or.inl rfl)
  have he := hc D hD hub _ _ (w.positive i hi) u.p a
  refine ⟨u.budget D X w.strength hD hub he,?_⟩
  exact (add_le_add_right (u.charge_le _ _ _ _ _ he w.cap) _).trans hu

theorem SpinProfile.exterior (p : SpinProfile w a h η ε) (hc : ChainCounts S γ)
    (hk : 0 ≤ κ) (ht : RowTolerance S γ o w.r h κ)
    (L : bonds S → ℝ) (Y : Set S) (hL : ∀ e, 0 ≤ L e) (hub : ∀ e, L e ≤ γ) :
    ExteriorBudget w L Y a h (w.exteriorPrice (κ + η) ε ε) :=
  ⟨_,_,_,p.full hc hk ht,p.reduced hc L Y hL hub,le_rfl⟩

theorem SpinProfile.row_le (p : SpinProfile w a h η ε) (hc : ChainCounts S γ)
    (hk : 0 ≤ κ) (ht : RowTolerance S γ o w.r h κ)
    (L : bonds S → ℝ) (Y : Set S) (hL : ∀ e, 0 ≤ L e) (hub : ∀ e, L e ≤ γ) :
    terminalRow (spinGraph S) L Y a (fun y => h y.val) ≤ 1 + (κ+η) := by
  have hr := (abs_le.mp ((p.full hc hk ht).root w.k le_rfl h (Or.inl rfl))).2
  apply (terminalRow_mono _ (fun _ => γ) _ ∅ _ _ _ hL hub
    (Set.empty_subset _) (fun _ => p.nonneg _)).trans
  linarith only [hr]

end
end IsingLattice
