import Ising4D.formal.SeriesRate
import Ising4D.formal.ManyVisit

/-!
# Quantitative finite joint comparison from spin inputs

The chain hypothesis is derived here from the two labelled coefficient
inputs of the many-visit estimate. Initial and displaced roots use full
profiles of the same accuracy. Both graph reductions and the joint
test can vary with the volume.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real Filter
open scoped Classical

variable {S : Finset Site} {o : Site} {m M m' R : ℕ}
variable {β γ B C β' B' C' η ε κ d U Z : ℝ}
variable {D J L : bonds S → ℝ} {X Y : Set S} {a b : S} {h hstar : Site → ℝ}
variable {w : AnnularSeries S o m M β γ B C} {v : AnnularSeries S o m' M β' γ B' C'}

/-- The two coefficient obligations, in the normalizations of
ManyVisit.lean, imply the chain estimates for every reduced graph. -/
theorem chains_of_coefficients (S : Finset Site) (γ : ℝ)
    (coeff : ∀ D : bonds S → ℝ, (∀ e, 0 ≤ D e) → ∃ Φ : CJN.Jet S,
      CJN.Links.Inputs Φ (fun x y => correlation (spinGraph S) D (pair x y)) ∧
      ∀ (a y : S) (zs : List S), (∑ K : Set S, clusterMass (spinGraph S) D a y K *
        (if ∀ z ∈ zs, z ∈ K then (1:ℝ) else 0)) ≤
          Φ (a :: y :: zs.flatMap (fun z => [z,z]))) : ChainCounts S γ := by
  intro D hD _ P w hw p a y
  obtain ⟨Φ,hΦ,hl⟩ := coeff D hD
  exact chain_bound (spinGraph S) D P w (p+1) a y hD hw hΦ (hl a y)

theorem RowTolerance.restrict (t : RowTolerance S γ o R h κ) {r : ℕ} (hr : r ≤ R) :
    RowTolerance S γ o r h κ := by
  intro x hx v hv
  exact t x (hx.trans hr) v
    (hv.imp_right fun ⟨z,hz,he⟩ => ⟨z,hz.trans hr,he⟩)

/-- A concrete price in terms of a common numerical accuracy and
the number of bands, for every signed joint observation. -/
theorem spin_gap (q : TwoEnds S o m M γ J L D X Y) (hc : ChainCounts S γ)
    (hk : 0 ≤ κ) (t : RowTolerance S γ o w.r h κ) (t' : RowTolerance S γ o w.r hstar κ)
    (tv : RowTolerance S γ o v.r h κ)
    (p : SpinProfile w a h η ε) (p' : SpinProfile w a hstar η ε)
    (marks : ∀ i < w.k, ∀ z ∈ (w.b i).sites, SpinProfile v z h η ε)
    (finish : SpinProfile v b h η ε)
    (s : SeriesRate w (κ+η) ε d U) (sv : SeriesRate v (κ+η) ε d U)
    (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ)
    (ht : ∀ y, PairObserves (insideCut S o m) (outsideCut S o M) (Ψ y))
    (hZ : 0 ≤ Z) (hb : ∀ y n l, |Ψ y n l| ≤ Z) :
    |terminalObserve (spinGraph S) D (X ∪ Y) a (fun y => h y.val) (fun y n => Ψ y n n) -
      terminalObserve (spinGraph S) J X a (fun y => hstar y.val)
        (fun _ n => terminalObserve (spinGraph S) L Y b (fun y => h y.val)
          (fun y l => Ψ y n l))| ≤ Z * (121 * U^4 * d) := by
  have hL (e) := (q.arms.nonneg e).trans (q.arms.outer e)
  have hJ (e) := (q.arms.nonneg e).trans (q.arms.inner e)
  have hD (e) := (q.arms.inner e).trans (q.arms.bound_inner e)
  have hu := p.reduced hc D (X ∪ Y) q.arms.nonneg hD
  have hu' := p'.reduced hc J X hJ q.arms.bound_inner
  have he := finite_gap q (p.full hc hk t) hu (p'.full hc hk t') hu'
    (fun i hi z hz => (marks i hi z hz).exterior hc hk tv L Y hL q.arms.bound_outer)
    (finish.exterior hc hk tv L Y hL q.arms.bound_outer) Ψ ht hZ hb
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hZ
  apply s.gap_le sv
  · have hθ := p.row_error
    have h₁ : 1+η ≤ (2:ℝ) := by linarith only [s.row_small,hk]
    apply (p.ambient hc).shortCharge.trans
    rw [← mul_assoc,mul_comm (2:ℝ)]
    exact mul_le_mul ((mul_le_of_le_one_left (Nat.cast_nonneg _) w.rate_le).trans s.count_le)
      h₁ (by positivity) (zero_le_one.trans s.one_le)
  · exact terminalRow_nonneg _ _ _ _ _ hL (fun _ => p.nonneg _)
  · apply (finish.row_le hc hk tv L Y hL q.arms.bound_outer).trans
    linarith only [sv.row_small]

/-- At fixed temperature and finite maximum mark radius R, choose
the free volume last. The tolerance is then uniform in the reduced
graphs, roots, profiles and observations displayed in the conclusion. -/
theorem spin_gap_eventually (hγ : 0 ≤ γ) (o : Site) (R : ℕ)
    (hh : ∀ y, 0 ≤ h y) (hh' : ∀ y, 0 ≤ hstar y) (hk : 0 < κ) :
    ∀ᶠ S : Finset Site in atTop, ChainCounts S γ →
      ∀ (w : AnnularSeries S o m M β γ B C) (v : AnnularSeries S o m' M β' γ B' C'),
        w.r ≤ R → v.r ≤ R →
        ∀ (J L D : bonds S → ℝ) (X Y : Set S), TwoEnds S o m M γ J L D X Y →
          ∀ a b : S, SpinProfile w a h η ε → SpinProfile w a hstar η ε →
            (∀ i < w.k, ∀ z ∈ (w.b i).sites, SpinProfile v z h η ε) →
            SpinProfile v b h η ε →
            SeriesRate w (κ+η) ε d U → SeriesRate v (κ+η) ε d U →
            ∀ Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ,
              (∀ y, PairObserves (insideCut S o m) (outsideCut S o M) (Ψ y)) →
              0 ≤ Z → (∀ y n l, |Ψ y n l| ≤ Z) →
              |terminalObserve (spinGraph S) D (X ∪ Y) a (fun y => h y.val)
                (fun y n => Ψ y n n) -
                terminalObserve (spinGraph S) J X a (fun y => hstar y.val)
                  (fun _ n => terminalObserve (spinGraph S) L Y b (fun y => h y.val)
                    (fun y l => Ψ y n l))| ≤ Z * (121 * U^4 * d) := by
  filter_upwards [RowTolerance.eventually hγ o R hh hk,RowTolerance.eventually hγ o R hh' hk]
    with S ht ht' hc w v hw hv J L D X Y q a b p p' marks finish s sv
  exact spin_gap q hc hk.le (ht.restrict hw) (ht'.restrict hw) (ht.restrict hv)
    p p' marks finish s sv

end
end IsingLattice
