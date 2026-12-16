import Ising4D.formal.LatticeResidual

/-!
# One annulus and arbitrary reductions on its two sides

The homogeneous graph is at the actual strength γ. A single margin
of one lattice step suffices to express side conditions by the left
endpoint of a bond. No restriction on the number of changed bonds is
needed. The mask may remove labels even when the corresponding row
vanishes.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real
open scoped Classical

/-- J keeps the inner changes, L the outer changes, D both. -/
structure TwoEnds (S : Finset Site) (o : Site) (m M : ℕ) (γ : ℝ)
    (J L D : bonds S → ℝ) (X Y : Set S) : Prop where
  arms : ArmGraphs S o m M J L D (fun _ => γ) X Y
  no_outer : ∀ e, ¬ insideCut S o m e → J e = γ
  no_inner : ∀ e, ¬ outsideCut S o M e → L e = γ

/-- All earlier supplement belts lie between the two cuts l and r.
Both projection gaps use these common cuts. -/
structure BandRange (S : Finset Site) (m M l r : ℕ) (β B C : ℝ)
    (b : ℕ → MarkerBand S) (k : ℕ) : Prop where
  inner : GapScale β B C m l
  outer : GapScale β B C r M
  starts : ∀ i < k, m ≤ (b i).inner
  ends : ∀ i < k, (b i).outer ≤ r
  visible : ∀ i < k, l ≤ (b i).detector

variable {S : Finset Site} {o : Site} {m M l r : ℕ} {β γ B C T α : ℝ}
variable {J L D : bonds S → ℝ} {X Y : Set S}
variable {b : ℕ → MarkerBand S} {k : ℕ}

theorem BandRange.earlier (g : BandRange S m M l r β B C b k) (o : Site) :
    ∀ i < k, ∀ e, (b i).visible (spinGraph S) (radiusAt S o) e → insideCut S o r e := by
  intro i hi e he
  apply le_trans _ (g.ends i hi)
  exact not_lt.mp (fun h => he (Or.inr (Or.inl h)))

theorem BandRange.later (g : BandRange S m M l r β B C b k) (o : Site) :
    ∀ i < k, ∀ e, (b i).visible (spinGraph S) (radiusAt S o) e →
      l ≤ radiusAt S o ((spinGraph S).left e) := by
  intro i hi e he
  apply (g.visible i hi).trans
  exact not_lt.mp (fun h => he (Or.inl (Or.inl h)))

theorem TwoEnds.at_band (q : TwoEnds S o m M γ J L D X Y)
    (g : BandRange S m M l r β B C b k) (i : ℕ) (hi : i < k) :
    ArmGraphs S o (b i).inner (b i).outer J L D (fun _ => γ) X Y := by
  have hu := (g.ends i hi).trans g.outer.lt.le
  exact ⟨q.arms.nonneg,q.arms.inner,q.arms.outer,q.arms.bound_inner,q.arms.bound_outer,
    fun e he => q.arms.short e (he.trans hu),
    fun e he => q.arms.long e (lt_of_le_of_lt (g.starts i hi) he),
    fun _ hx => le_trans (q.arms.inner_mask hx) (g.starts i hi),
    fun _ hy => lt_of_le_of_lt hu (q.arms.outer_mask hy)⟩

theorem TwoEnds.outer_defect (q : TwoEnds S o m M γ J L D X Y)
    (g : GapScale β B C r M) (hγβ : γ ≤ β) :
    1 - partition_ratio (spinGraph S) J D (insideCut S o r) ≤ gapError B C r M := by
  have h := g.partial_defect S o J D (insideCut S o r) (outsideCut S o M)
    q.arms.nonneg q.arms.inner (fun e => (q.arms.bound_inner e).trans hγβ)
    (fun e he => q.arms.short e (not_lt.mp he)) (Or.inl ⟨fun _ h => h,fun _ h => LT.lt.le h⟩)
  exact sub_le_comm.mpr h.1

theorem TwoEnds.inner_defect (q : TwoEnds S o m M γ J L D X Y)
    (g : GapScale β B C m l) (hγβ : γ ≤ β) :
    1 - partition_ratio (spinGraph S) (fun _ => γ) J
      (fun e => l ≤ radiusAt S o ((spinGraph S).left e)) ≤ gapError B C m l := by
  have h := g.partial_defect S o (fun _ => γ) J
    (fun e => l ≤ radiusAt S o ((spinGraph S).left e)) (insideCut S o m)
    (fun e => (q.arms.nonneg e).trans (q.arms.inner e)) q.arms.bound_inner
    (fun _ => hγβ) q.no_outer (Or.inr ⟨fun _ h => h,fun _ h => h⟩)
  exact sub_le_comm.mpr h.1

/-- Restore all earlier supplements with the first current fixed. -/
theorem TwoEnds.prefix_change (q : TwoEnds S o m M γ J L D X Y)
    (g : BandRange S m M l r β B C b k) (hγβ : γ ≤ β)
    (i : ℕ) (hi : i ≤ k) (hw : ∀ j < i, (b j).Positive)
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1) (n : Counts (bonds S)) :
    |prefixWeight (spinGraph S) D (radiusAt S o) b T α i n -
      prefixWeight (spinGraph S) J (radiusAt S o) b T α i n| ≤
      (i : ℝ) * gapError B C r M := by
  rw [abs_sub_comm]
  apply (prefixWeight_change (spinGraph S) J D (insideCut S o r) (radiusAt S o)
    b i n q.arms.nonneg q.arms.inner
    (fun e he => q.arms.short e (le_trans he g.outer.lt.le))
    (fun j hj => g.earlier o j (lt_of_lt_of_le hj hi)) hw hT hα hc).trans
  exact mul_le_mul_of_nonneg_left (q.outer_defect g.outer hγβ) (Nat.cast_nonneg _)

/-- Derived finite (sgresidual). Both changes of graph can cost the
smaller row. The second inequality bounds these by the full row. -/
theorem TwoEnds.restore_residual (q : TwoEnds S o m M γ J L D X Y)
    (g : BandRange S m M l r β B C b k) (hγβ : γ ≤ β)
    (a : S) (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) (hw : ∀ i < k, (b i).Positive)
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1) :
    prefixMass (spinGraph S) D (X ∪ Y) a h (radiusAt S o) b T α k ≤
      prefixMass (spinGraph S) (fun _ => γ) ∅ a h (radiusAt S o) b T α k +
      ((k:ℝ)+1) * (gapError B C r M + gapError B C m l) *
        terminalRow (spinGraph S) (fun _ => γ) ∅ a h := by
  have hJ (e) := (q.arms.nonneg e).trans (q.arms.inner e)
  have h₁ := prefixMass_restore (spinGraph S) J D (insideCut S o r) (radiusAt S o)
    b k X (X ∪ Y) a h Set.subset_union_left hh q.arms.nonneg q.arms.inner
    (fun e he => q.arms.short e (le_trans he g.outer.lt.le)) (g.earlier o) hw hT hα hc
    (q.outer_defect g.outer hγβ)
  have h₂ := prefixMass_restore (spinGraph S) (fun _ => γ) J
    (fun e => l ≤ radiusAt S o ((spinGraph S).left e)) (radiusAt S o) b k ∅ X a h
    (Set.empty_subset _) hh hJ q.arms.bound_inner
    (fun e he => q.no_outer e (not_le.mpr (lt_of_lt_of_le g.inner.lt he)))
    (g.later o) hw hT hα hc (q.inner_defect g.inner hγβ)
  have h₃ := terminalRow_mono (spinGraph S) (fun _ => γ) D ∅ (X ∪ Y) a h
    q.arms.nonneg (q.arms.inner.trans q.arms.bound_inner) (Set.empty_subset _) hh
  have h₄ := terminalRow_mono (spinGraph S) (fun _ => γ) J ∅ X a h hJ
    q.arms.bound_inner (Set.empty_subset _) hh
  have h₅ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (by positivity : 0 ≤ (k:ℝ)+1)
    g.outer.error_nonneg)
  have h₆ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg (by positivity : 0 ≤ (k:ℝ)+1)
    g.inner.error_nonneg)
  linarith only [h₁,h₂,h₅,h₆]

end
end IsingLattice
