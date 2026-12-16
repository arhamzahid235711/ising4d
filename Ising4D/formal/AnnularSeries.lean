import Ising4D.formal.GapRestoration
import Ising4D.formal.ArmContrast

/-!
# Data for a common finite series of marked insertions

A series does not choose a root or terminal. This permits one
exterior expansion for several displaced roots. The full profile
contains precisely the row and moment data for the residual estimate.
The depleted price uses the actual marked graph and terminal mask.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real
open scoped Classical

/-- The two reference tests read inner bonds at m and exterior bonds
past M. Additional internal cuts l and r enclose all marker belts. -/
structure AnnularSeries (S : Finset Site) (o : Site) (m M : ℕ) (β γ B C : ℝ) where
  k : ℕ
  l : ℕ
  r : ℕ
  b : ℕ → MarkerBand S
  T : ℝ
  α : ℝ
  strength : 0 ≤ γ
  upper : γ ≤ β
  cap : 0 < T
  rate : 0 ≤ α
  rate_le : α ≤ 1
  scaled : α*T ≤ 1
  cuts : BandRange S m M l r β B C b k
  order : ∀ i < k, ∀ j < i, (b j).outer ≤ (b i).inner
  positive : ∀ i < k, (b i).Positive
  spin : ∀ i < k, ∀ z ∈ (b i).sites, 0 < G γ (z.val-o)
  normalized : ∀ i < k, ∑ z ∈ (b i).sites, (b i).weight z * G γ (z.val-o) = 1

variable {S : Finset Site} {o : Site} {m M : ℕ} {β γ B C η ε ξ : ℝ}
variable {D J L : bonds S → ℝ} {X Y : Set S} {a : S} {h : Site → ℝ}

/-- The full law only. Error η bounds the finite rows at all required
roots. Error ε bounds the explicit charge of Section 6 of the audit. -/
structure FullProfile (w : AnnularSeries S o m M β γ B C)
    (a : S) (h : Site → ℝ) (η ε : ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ h y
  row_error : 0 ≤ η
  price_nonneg : 0 ≤ ε
  root : ∀ i ≤ w.k, ∀ v ∈ laterRules γ o h w.b w.k i,
    |terminalRow (spinGraph S) (fun _ => γ) ∅ a (fun y => v y.val) - 1| ≤ η
  mark : ∀ i < w.k, ∀ v ∈ laterRules γ o h w.b w.k (i+1), ∀ z ∈ (w.b i).sites,
    |terminalRow (spinGraph S) (fun _ => γ) ∅ z (fun y => v y.val) - 1| ≤ η
  price : ∀ i < w.k, ∀ v ∈ laterRules γ o h w.b w.k (i+1),
    ∃ u : BandBudget S o a β γ B C w.T (fun _ => γ) ∅ (w.b i) v, u.charge ≤ ε

/-- Only h is needed in a depleted profile. The additional price is
the change of i earlier supplement laws integrated on the restored
pair, before multiplying by the expansion rate. -/
def ReducedPrice (w : AnnularSeries S o m M β γ B C)
    (a : S) (h : Site → ℝ) (D : bonds S → ℝ) (X : Set S) (ξ : ℝ) : Prop :=
  ∀ i < w.k, ∃ u : BandBudget S o a β γ B C w.T D X (w.b i) h,
    u.charge + (i:ℝ) * gapError B C w.r M * (u.Q * (u.F + u.δ)) ≤ ξ

def AnnularSeries.drift (w : AnnularSeries S o m M β γ B C) (η ε : ℝ) (i : ℕ) : ℝ :=
  (i:ℝ)^2 * w.α * (ε + (η*(1+η) + η)) + η

def AnnularSeries.residualPrice (w : AnnularSeries S o m M β γ B C) (η ε : ℝ) : ℝ :=
  exp (-(w.k:ℝ)*w.α) + w.drift η ε w.k +
    ((w.k:ℝ)+1) * (gapError B C w.r M + gapError B C m w.l) * (1+η)

def AnnularSeries.expansionPrice (w : AnnularSeries S o m M β γ B C)
    (η ε ξ : ℝ) : ℝ :=
  w.residualPrice η ε + w.α * (w.k:ℝ) * ξ

variable {w : AnnularSeries S o m M β γ B C}

theorem FullProfile.full_residual (p : FullProfile w a h η ε) :
    (∀ i ≤ w.k, ∀ v ∈ laterRules γ o h w.b w.k i,
      |prefixMass (spinGraph S) (fun _ => γ) ∅ a (fun y => v y.val)
          (radiusAt S o) w.b w.T w.α i - (1-w.α)^i| ≤ w.drift η ε i) ∧
    prefixMass (spinGraph S) (fun _ => γ) ∅ a (fun y => h y.val)
      (radiusAt S o) w.b w.T w.α w.k ≤ exp (-(w.k:ℝ)*w.α) + w.drift η ε w.k := by
  have hu := lattice_residual w.strength w.upper o a h p.nonneg w.b w.k
    w.cap w.rate w.rate_le w.scaled p.price_nonneg p.row_error w.positive
    w.spin w.normalized w.order p.root p.mark p.price
  refine ⟨hu.1,hu.2.trans_eq ?_⟩
  exact add_assoc _ _ _

/-- The prior row for a point mark is evaluated with the same
full-lattice normalization as the mark weights. -/
theorem FullProfile.short_geometric (p : FullProfile w a h η ε)
    (i : ℕ) (hi : i < w.k) (z : S) (hz : z ∈ (w.b i).sites) :
    |prefixArm (spinGraph S) (fun _ => γ) a (radiusAt S o) w.b w.T w.α i z -
      G γ (z.val-o) * (1-w.α)^i| ≤ G γ (z.val-o) * w.drift η ε i := by
  let s := latticeLanding γ o h w.b w.k w.positive w.spin w.normalized
  have he := s.point_prefix (spinGraph S) (fun _ => γ) a (radiusAt S o) w.T w.α i hi z hz
  have huv : s.u z = G γ (z.val-o) := rfl
  rw [he,huv,← mul_sub,abs_mul,abs_of_pos (w.spin i hi z hz)]
  exact mul_le_mul_of_nonneg_left
    (p.full_residual.1 i hi.le (s.next i z) (s.landing i hi z)) (w.spin i hi z hz).le

theorem FullProfile.depleted_residual (p : FullProfile w a h η ε)
    (q : TwoEnds S o m M γ J L D X Y) :
    prefixMass (spinGraph S) D (X ∪ Y) a (fun y => h y.val)
      (radiusAt S o) w.b w.T w.α w.k ≤ w.residualPrice η ε := by
  have ht := q.restore_residual w.cuts w.upper a (fun y => h y.val)
    (fun y => p.nonneg _) w.positive w.cap.le w.rate w.scaled
  have hr := (abs_le.mp (p.root w.k le_rfl h (Or.inl rfl))).2
  have hrow : terminalRow (spinGraph S) (fun _ => γ) ∅ a (fun y => h y.val) ≤ 1+η := by
    linarith only [hr]
  exact ht.trans (add_le_add p.full_residual.2
    (mul_le_mul_of_nonneg_left hrow (mul_nonneg (by positivity)
      (add_nonneg w.cuts.outer.error_nonneg w.cuts.inner.error_nonneg))))

/-- The i-th candidate split measure, with all earlier supplements
already restored to J. -/
def AnnularSeries.armAverage (w : AnnularSeries S o m M β γ B C)
    (J L : bonds S → ℝ) (X Y : Set S) (a : S) (h : Site → ℝ) (i : ℕ)
    (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ) : ℝ :=
  ∑ z ∈ (w.b i).sites, (w.b i).weight z *
    splitVisit (spinGraph S) J L X Y a z (fun y => h y.val)
      (fun y _ n k => prefixWeight (spinGraph S) J (radiusAt S o) w.b w.T w.α i n * Ψ y n k)

def AnnularSeries.expansion (w : AnnularSeries S o m M β γ B C)
    (J L : bonds S → ℝ) (X Y : Set S) (a : S) (h : Site → ℝ)
    (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ) : ℝ :=
  w.α * ∑ i ∈ range w.k, w.armAverage J L X Y a h i Ψ

end
end IsingLattice
