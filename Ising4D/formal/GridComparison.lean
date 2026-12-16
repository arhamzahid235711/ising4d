import Ising4D.formal.GridPlan
import Ising4D.formal.PalmComparison

/-!
# The simultaneous comparison on two consecutive integer series

All observations, reductions and roots can vary after taking a large
enough finite volume. The second root is only constrained by n. No
comparison at a fixed exterior label is used in forming the product.
-/

namespace IsingLattice.Grid

noncomputable section

open IsingCurrent CurrentSwitch Finset Real Filter
open scoped Classical

def Comparison (γ : ℝ) (o : Site) (h : Site → ℝ) (m n M : ℕ) (d : ℝ) : Prop :=
  ∀ᶠ S : Finset Site in atTop,
    ∀ (J L D : bonds S → ℝ) (X Y : Set S), TwoEnds S o m M γ J L D X Y →
      ∀ a b : S, radiusAt S o a ≤ m → radiusAt S o b ≤ n →
        ∀ (Z : ℝ) (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ),
          (∀ y, PairObserves (insideCut S o m) (outsideCut S o M) (Ψ y)) →
          0 ≤ Z → (∀ y r l, |Ψ y r l| ≤ Z) →
          |terminalObserve (spinGraph S) D (X ∪ Y) a (fun y => h y.val)
            (fun y r => Ψ y r r) -
            terminalObserve (spinGraph S) J X a (fun _ => (chi γ)⁻¹)
              (fun _ r => terminalObserve (spinGraph S) L Y b (fun y => h y.val)
                (fun y l => Ψ y r l))| ≤ Z * d

variable {γ B C c H η ε κ d U d' : ℝ} {D m n M k m' n' M' : ℕ}
variable {o : Site} {h : Site → ℝ}

theorem Comparison.restrict (q : Comparison γ o h m n M d)
    (hm : m' ≤ m) (hn : n' ≤ n) (hM : M ≤ M') (hd : d ≤ d') :
    Comparison γ o h m' n' M' d' := by
  filter_upwards [q] with S hS J L K X Y t a b ha hb Z Ψ hΨ hZ hv
  have t' : TwoEnds S o m M γ J L K X Y := by
    exact ⟨⟨t.arms.nonneg,t.arms.inner,t.arms.outer,t.arms.bound_inner,t.arms.bound_outer,
        fun e he => t.arms.short e (he.trans hM),
        fun e he => t.arms.long e (lt_of_le_of_lt hm he),
        fun _ hx => le_trans (t.arms.inner_mask hx) hm,
        fun _ hy => lt_of_le_of_lt hM (t.arms.outer_mask hy)⟩,
      fun e he => t.no_outer e (fun h => he (le_trans h hm)),
      fun e he => t.no_inner e (fun h => he (lt_of_le_of_lt hM h))⟩
  have ht (y : S) : PairObserves (insideCut S o m) (outsideCut S o M) (Ψ y) :=
    fun r l r' l' hr hl => hΨ y r l r' l'
      (fun e he => hr e (le_trans he hm)) (fun e he => hl e (lt_of_le_of_lt hM he))
  exact (hS J L K X Y t' a b (ha.trans hm) (hb.trans hn) Z Ψ ht hZ hv).trans
    (mul_le_mul_of_nonneg_left hd hZ)

/-- The actual finite current comparison from one numerical plan and
two admissible meshes. -/
theorem Plan.comparison (q : Plan B C c H η ε κ d U D M k)
    (u : Mesh γ B C c D m M k) (v : Mesh γ B C c D n M k)
    (hn : level D m k ≤ n) (hk : 0 < κ)
    (t : UniformTerminal γ o (level D n k) h H η)
    (t' : UniformTerminal γ o (level D n k) (fun _ => (chi γ)⁻¹) H η) :
    Comparison γ o h m n M (121 * U^4 * d) := by
  filter_upwards [q.profiles u v hn t t',
    RowTolerance.eventually u.temperature.1 o (level D n k) t.nonneg hk,
    RowTolerance.eventually u.temperature.1 o (level D n k) t'.nonneg hk]
    with S hp ht ht' J L K X Y g a b ha hb Z Ψ hΨ hZ hv
  obtain ⟨w,w',hw,hw',p,p',marks,finish,s,sv⟩ := hp a b ha hb
  exact spin_gap g (chain_counts S γ) hk.le (ht.restrict hw) (ht'.restrict hw) (ht.restrict hw')
    p p' marks finish s sv Ψ hΨ hZ hv

theorem Comparison.palm (q : Comparison γ 0 (fun _ => (chi γ)⁻¹) m n M d)
    (hγ : 0 ≤ γ) : Cylinder.FullComparison γ m M d := by
  filter_upwards [q] with S hS a ha Ψ ht hb
  have t : TwoEnds S 0 m M γ (fun _ => γ) (fun _ => γ) (fun _ => γ) ∅ ∅ :=
    ⟨⟨fun _ => hγ,le_rfl,le_rfl,le_rfl,le_rfl,fun _ _ => rfl,fun _ _ => rfl,
        Set.empty_subset _,Set.empty_subset _⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  have he : radiusAt S 0 a = 0 := by simp [radiusAt,ha]
  have hu := hS _ _ _ _ _ t a a (by simp [he]) (by simp [he]) 1
    (fun _ => Ψ) (fun _ => ht) zero_le_one (fun _ => hb)
  simpa only [Set.empty_union,one_mul] using hu

end
end IsingLattice.Grid
