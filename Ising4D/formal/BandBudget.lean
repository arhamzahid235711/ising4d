import Ising4D.formal.CappedInsertion
import Ising4D.formal.FiniteResidual
import Ising4D.formal.PrefixTransfer

/-!
# Quantitative inputs for one band of the residual expansion

The budget records the homogeneous spin inputs, actual radii, local
terminal bounds, short spin sum and one raw moment. The tested
insertion inequality and its error are derived from these data.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset
open scoped Classical

/-- The actual mark geometry for a single insertion. -/
structure BandGeometry (S : Finset Site) (o : Site) (a : S)
    (β B C : ℝ) (b : MarkerBand S) : Prop where
  tested : GapScale β B C b.inner b.outer
  spurious : GapScale β B C b.detector b.lower
  root : radiusAt S o a ≤ b.inner
  order : b.inner ≤ b.detector
  lower_bound : ∀ z ∈ b.sites, b.lower ≤ radiusAt S o z
  upper_bound : ∀ z ∈ b.sites, 4 * radiusAt S o z ≤ b.outer
  positive : b.Positive

/-- Explicit data priced by the finite comparison. The moment U uses
the same D and same terminal exclusion X as the input marker. -/
structure BandBudget (S : Finset Site) (o : Site) (a : S) (β γ B C T : ℝ)
    (D : bonds S → ℝ) (X : Set S) (b : MarkerBand S) (h : Site → ℝ) where
  geometry : BandGeometry S o a β B C b
  f : Site → ℝ
  H : ℝ
  F : ℝ
  δ : ℝ
  A : ℝ
  Q : ℝ
  U : ℝ
  p : ℕ
  terminal : TerminalControl γ o b.outer h f H F δ
  total : ∑ z ∈ b.sites, b.weight z ≤ A
  short : ∑ z ∈ b.sites, b.weight z * G γ (z.val - a.val) ≤ Q
  moment : markerMoment (spinGraph S) D X a (fun y => h y.val) b.sites b.weight (p+1) ≤ U

variable {S : Finset Site} {o : Site} {a : S} {β γ B C T α : ℝ}
variable {D J L K : bonds S → ℝ} {X Y : Set S} {b : MarkerBand S} {h : Site → ℝ}

def BandBudget.charge (u : BandBudget S o a β γ B C T D X b h) : ℝ :=
  capCharge B C (u.F + u.δ) u.A u.U T u.p b.detector b.outer b.lower +
    4 * bandCharge B C (u.F + u.δ) (nearCharge C u.H b.outer)
      u.A u.Q b.inner b.outer b.lower

def insideCut (S : Finset Site) (o : Site) (m : ℕ) (e : bonds S) : Prop :=
  radiusAt S o ((spinGraph S).left e) ≤ m

def outsideCut (S : Finset Site) (o : Site) (M : ℕ) (e : bonds S) : Prop :=
  M < radiusAt S o ((spinGraph S).left e)

theorem earlier_visible {c b : MarkerBand S} (o : Site) (h : c.outer ≤ b.inner)
    (e : bonds S) (he : c.visible (spinGraph S) (radiusAt S o) e) :
    insideCut S o b.inner e := by
  apply le_trans _ h
  exact not_lt.mp (fun h' => he (Or.inr (Or.inl h')))

theorem BandBudget.joint (u : BandBudget S o a β γ B C T D (X ∪ Y) b h)
    (hγ : 0 ≤ γ) (hγβ : γ ≤ β) (hT : 0 < T)
    (q : ArmGraphs S o b.inner b.outer J L D K X Y) (hub : ∀ e, K e ≤ γ)
    (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ)
    (ht : ∀ y, PairObserves (insideCut S o b.inner) (outsideCut S o b.outer) (Ψ y))
    {Z : ℝ} (hZ : 0 ≤ Z) (hb : ∀ y n k, |Ψ y n k| ≤ Z) :
    |testedMarker (spinGraph S) D (X ∪ Y) a (fun y => h y.val)
        (radiusAt S o) b.detector b.outer b.sites b.weight T (fun y n => Ψ y n n) -
      ∑ z ∈ b.sites, b.weight z * splitVisit (spinGraph S) J L X Y a z
        (fun y => h y.val) (fun y _ => Ψ y)| ≤ Z * u.charge :=
  u.terminal.capped_band u.geometry.tested u.geometry.spurious hγ hγβ le_rfl
    S J L D K X Y q hub (insideCut S o b.inner) (outsideCut S o b.outer)
    (fun _ he => he) (fun _ he => he) a u.geometry.root u.geometry.order
    b.sites b.weight u.geometry.positive u.geometry.lower_bound u.geometry.upper_bound
    u.total u.short T hT u.p u.moment Ψ ht hZ hb

/-- Test a prefix depending on all earlier markers. At this step the
prefix still uses the smaller supplement law D. -/
theorem prefix_test (b : ℕ → MarkerBand S) (i : ℕ)
    (u : BandBudget S o a β γ B C T D (X ∪ Y) (b i) h)
    (hγ : 0 ≤ γ) (hγβ : γ ≤ β) (hT : 0 < T) (hα : 0 ≤ α) (hc : α*T ≤ 1)
    (q : ArmGraphs S o (b i).inner (b i).outer J L D K X Y) (hub : ∀ e, K e ≤ γ)
    (hw : ∀ j < i, (b j).Positive) (horder : ∀ j < i, (b j).outer ≤ (b i).inner)
    (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ)
    (ht : ∀ y, PairObserves (insideCut S o (b i).inner) (outsideCut S o (b i).outer) (Ψ y))
    {Z : ℝ} (hZ : 0 ≤ Z) (hb : ∀ y n k, |Ψ y n k| ≤ Z) :
    |prefixLoad (spinGraph S) D (X ∪ Y) a (fun y => h y.val) (radiusAt S o) b T α i
        (fun y n => Ψ y n n) -
      ∑ z ∈ (b i).sites, (b i).weight z * splitVisit (spinGraph S) J L X Y a z
        (fun y => h y.val)
        (fun y _ n k => prefixWeight (spinGraph S) D (radiusAt S o) b T α i n * Ψ y n k)| ≤
      Z * u.charge := by
  let P := prefixWeight (spinGraph S) D (radiusAt S o) b T α i
  have hp := prefixWeight_bounds (spinGraph S) D (radiusAt S o) b i q.nonneg hw hT.le hα hc
  have hread : Observes (insideCut S o (b i).inner) P :=
    prefixWeight_observes (spinGraph S) D _ b T α i _
      (fun j hj => earlier_visible o (horder j hj))
  apply u.joint hγ hγβ hT q hub (fun y n k => P n * Ψ y n k) _ hZ
  · intro y n k
    rw [abs_mul,abs_of_nonneg (hp n).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp n).2).trans (hb y n k)
  · intro y n k n' k' hn hk
    exact congrArg₂ (· * ·) (hread n n' hn) (ht y n k n' k' hn hk)

/-- The insertion used in the finite residual constructor, now without
assuming an insertion estimate. Both outgoing graphs equal D. -/
theorem prefix_insert (b : ℕ → MarkerBand S) (i : ℕ)
    (u : BandBudget S o a β γ B C T D ∅ (b i) h)
    (hγ : 0 ≤ γ) (hγβ : γ ≤ β) (hT : 0 < T) (hα : 0 ≤ α) (hc : α*T ≤ 1)
    (hd : ∀ e, 0 ≤ D e) (hub : ∀ e, D e ≤ γ)
    (hw : ∀ j < i, (b j).Positive) (horder : ∀ j < i, (b j).outer ≤ (b i).inner) :
    |prefixLoad (spinGraph S) D ∅ a (fun y => h y.val) (radiusAt S o) b T α i
        (fun _ _ => 1) -
      splitPrefix (spinGraph S) D a (fun y => h y.val) (radiusAt S o) b T α i| ≤
        u.charge := by
  let P := prefixWeight (spinGraph S) D (radiusAt S o) b T α i
  have hp := prefixWeight_bounds (spinGraph S) D (radiusAt S o) b i hd hw hT.le hα hc
  have hread : Observes (insideCut S o (b i).inner) P :=
    prefixWeight_observes (spinGraph S) D _ b T α i _
      (fun j hj => earlier_visible o (horder j hj))
  have hP (n) : |P n| ≤ 1 := (abs_of_nonneg (hp n).1).trans_le (hp n).2
  have q : ArmGraphs S o (b i).inner (b i).outer D D D D ∅ ∅ :=
    ⟨hd,le_rfl,le_rfl,le_rfl,le_rfl,fun _ _ => rfl,fun _ _ => rfl,
      Set.empty_subset _,Set.empty_subset _⟩
  have hm : markerMoment (spinGraph S) D (∅ ∪ ∅) a (fun y => h y.val)
       (b i).sites (b i).weight (u.p+1) ≤ u.U := by
    rw [Set.empty_union]
    exact u.moment
  have hi := u.terminal.capped_band u.geometry.tested u.geometry.spurious hγ hγβ le_rfl
    S D D D D ∅ ∅ q hub (insideCut S o (b i).inner) (outsideCut S o (b i).outer)
    (fun _ he => he) (fun _ he => he) a u.geometry.root u.geometry.order
    (b i).sites (b i).weight u.geometry.positive u.geometry.lower_bound u.geometry.upper_bound
    u.total u.short T hT u.p hm (fun _ n _ => P n)
    (fun _ n _ n' _ hn _ => hread n n' hn) zero_le_one (fun _ n _ => hP n)
  have hsplit (z : S) :
      splitVisit (spinGraph S) D D ∅ ∅ a z (fun y => h y.val) (fun _ _ n _ => P n) =
        prefixArm (spinGraph S) D a (radiusAt S o) b T α i z *
          terminalRow (spinGraph S) D ∅ z (fun y => h y.val) := by
    simpa [terminalWeight,terminalObserve_one,prefixArm,P] using
      splitVisit_product (spinGraph S) D ∅ a (fun y => h y.val) D ∅ z P
        (fun _ _ => 1) hP (fun _ _ => le_of_eq abs_one)
  simp only [Set.empty_union,hsplit,one_mul] at hi
  simpa only [prefixLoad,mul_one,splitPrefix] using hi

end
end IsingLattice
