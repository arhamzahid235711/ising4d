import Ising4D.formal.GridProfile
import Ising4D.formal.SeriesRate

/-!
# One set of scalar inequalities for both series

The inputs of a plan are numbers. Its two universal inequalities are
over radii large enough to contain a geometric band or a projection
gap. There are no probabilistic or spin estimates in those fields.
-/

namespace IsingLattice.Grid

noncomputable section

open IsingCurrent Finset Real Filter
open scoped Classical

structure Plan (B C c H η ε κ d U : ℝ) (D M k : ℕ) where
  T : ℝ
  α : ℝ
  p : ℕ
  cap : 0 < T
  rate : 0 ≤ α
  rate_le : α ≤ 1
  scaled : α*T ≤ 1
  order : 36*((p+1:ℕ):ℝ)^2 * markCost ≤ T
  weight : 0 ≤ H
  ratio : gradientCost / c / D ≤ η
  row : 0 ≤ κ + η
  small : κ + η ≤ 1
  row_bound : κ + η ≤ d
  cost : 0 ≤ ε
  cost_bound : ε ≤ d
  count : (k:ℝ)+1 ≤ U
  residual : exp (-(k:ℝ)*α) ≤ d
  gap : ∀ x y : ℕ, 0 < x → D*x ≤ y → y ≤ M → gapError B C x y ≤ d
  charge : ∀ x L i : ℕ, 0 < x → D^4*x ≤ L → D^2*L ≤ M → i < k →
    price B C c T H η D x L M i p ≤ ε

variable {γ B C c H η ε κ d U : ℝ} {D m n M i k : ℕ}
variable {S : Finset Site} {o : Site} {a b : S} {h hstar : Site → ℝ}

def Plan.series (q : Plan B C c H η ε κ d U D M k) (u : Mesh γ B C c D m M k)
    (hS : ContainsTranslated S o (level D m k)) : AnnularSeries S o m M betaC γ B C :=
  u.series hS q.T q.α q.cap q.rate q.rate_le q.scaled

theorem Plan.profile (q : Plan B C c H η ε κ d U D M k) (u : Mesh γ B C c D m M k)
    (hS : ContainsTranslated S o (level D m k)) (ha : radiusAt S o a ≤ m)
    (t : UniformTerminal γ o (level D m k) h H η) :
    SpinProfile (q.series u hS) a h η ε := by
  apply u.profile hS ha q.cap q.rate q.rate_le q.scaled t q.weight q.ratio q.order q.cost
  intro i hi
  apply q.charge _ _ _ (u.pos i) _ u.room hi
  rw [← level_succ]
  exact u.mono hi

theorem Plan.series_rate (q : Plan B C c H η ε κ d U D M k) (u : Mesh γ B C c D m M k)
    (hS : ContainsTranslated S o (level D m k)) :
    SeriesRate (q.series u hS) (κ+η) ε d U := by
  refine ⟨q.row,q.small,q.row_bound,q.cost,q.cost_bound,q.count,
    q.gap m (D*m) u.start le_rfl ?_,q.gap _ _ (u.pos k) ?_ le_rfl,q.residual⟩
  · apply le_trans _ u.room
    exact (Nat.mul_le_mul_left _ (level_lower u.large m k)).trans (u.low k)
  · exact (u.low k).trans u.room

/-- Preselect both series before any depleted graph is given. -/
theorem Plan.profiles (q : Plan B C c H η ε κ d U D M k)
    (u : Mesh γ B C c D m M k) (v : Mesh γ B C c D n M k)
    (hn : level D m k ≤ n)
    (t : UniformTerminal γ o (level D n k) h H η)
    (t' : UniformTerminal γ o (level D n k) hstar H η) :
    ∀ᶠ S : Finset Site in atTop, ∀ a b : S, radiusAt S o a ≤ m → radiusAt S o b ≤ n →
      ∃ (w : AnnularSeries S o m M betaC γ B C) (w' : AnnularSeries S o n M betaC γ B C),
        w.r ≤ level D n k ∧ w'.r ≤ level D n k ∧
        SpinProfile w a h η ε ∧ SpinProfile w a hstar η ε ∧
        (∀ i < w.k, ∀ z ∈ (w.b i).sites, SpinProfile w' z h η ε) ∧
        SpinProfile w' b h η ε ∧ SeriesRate w (κ+η) ε d U ∧ SeriesRate w' (κ+η) ε d U := by
  filter_upwards [ContainsTranslated.eventually o (level D n k)] with S hS a b ha hb
  have hlt := hn.trans (level_lower u.large n k)
  have hs := hS.restrict hlt
  exact ⟨q.series u hs,q.series v hS,hlt,le_rfl,q.profile u hs ha (t.restrict hlt),
    q.profile u hs ha (t'.restrict hlt),
    fun _ hi _ hz => q.profile v hS ((u.mark_upper hi hz).trans hn) t,
    q.profile v hS hb t,q.series_rate u hs,q.series_rate v hS⟩

end
end IsingLattice.Grid
