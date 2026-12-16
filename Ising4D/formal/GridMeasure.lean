import Ising4D.formal.GridComparison
import Ising4D.formal.TerminalProduct

/-!
# Two independent infinite profiles and their joint cylinders

All three free limits are taken with the same full-lattice weights.
The reductions are arbitrary profiles J and L, supported at their
respective ends of the annulus. The simultaneous profile D is their
pointwise minimum. Deleted sites are masked even for repeated sources.
-/

namespace IsingLattice.Grid

noncomputable section

open MeasureTheory IsingCurrent CurrentSwitch Filter Cylinder Cylinder.Modified
open scoped Classical Topology

def innerSide (o : Site) (m : ℕ) (e : Edge) : Prop := maxRadius (e.val.1-o) ≤ m

def outerSide (o : Site) (M : ℕ) (e : Edge) : Prop := M < maxRadius (e.val.1-o)

structure Changes (γ : ℝ) (o : Site) (m M : ℕ)
    (J L D : Edge → ℝ) (X Y : Set Site) : Prop where
  inner : Reduced γ J
  outer : Reduced γ L
  overlap : ∀ e, D e = min (J e) (L e)
  inner_strength : ∀ e, ¬ innerSide o m e → J e = γ
  outer_strength : ∀ e, ¬ outerSide o M e → L e = γ
  inner_mask : ∀ x ∈ X, maxRadius (x-o) ≤ m
  outer_mask : ∀ y ∈ Y, M < maxRadius (y-o)

variable {γ Z d : ℝ} {o a b : Site} {m n M : ℕ} {h : Site → ℝ} {H : Finset Edge}
variable {J L D : Edge → ℝ} {X Y : Set Site}

theorem Changes.both (t : Changes γ o m M J L D X Y) : Reduced γ D :=
  ⟨fun e => by rw [t.overlap]; exact le_min (t.inner.nonneg e) (t.outer.nonneg e),
    fun e => by rw [t.overlap]; exact (min_le_left _ _).trans (t.inner.upper e)⟩

theorem Changes.full (hγ : 0 ≤ γ) (o : Site) (m M : ℕ) :
    Changes γ o m M (fun _ => γ) (fun _ => γ) (fun _ => γ) ∅ ∅ :=
  ⟨⟨fun _ => hγ,fun _ => le_rfl⟩,⟨fun _ => hγ,fun _ => le_rfl⟩,
    fun _ => (min_self _).symm,fun _ _ => rfl,fun _ _ => rfl,
    fun _ h => h.elim,fun _ h => h.elim⟩

theorem Changes.finite (t : Changes γ o m M J L D X Y) (S : Finset Site) :
    TwoEnds S o m M γ (profile J S) (profile L S) (profile D S)
      {x : S | x.val ∈ X} {y : S | y.val ∈ Y} := by
  refine ⟨⟨profile_nonneg t.both.nonneg _,?_,?_,fun _ => t.inner.upper _,
    fun _ => t.outer.upper _,?_,?_,fun _ hx => t.inner_mask _ hx,
    fun _ hy => t.outer_mask _ hy⟩,
    fun e he => t.inner_strength (label S e) he,
    fun e he => t.outer_strength (label S e) he⟩
  · exact fun _ => (t.overlap _).trans_le (min_le_left _ _)
  · exact fun _ => (t.overlap _).trans_le (min_le_right _ _)
  · intro e he
    have hl := t.outer_strength (label S e) (not_lt.mpr he)
    exact (t.overlap _).trans (min_eq_left ((t.inner.upper _).trans_eq hl.symm))
  · intro e he
    have hj := t.inner_strength (label S e) (not_le.mpr he)
    exact (t.overlap _).trans (min_eq_right ((t.outer.upper _).trans_eq hj.symm))

theorem Comparison.cylinder (q : Comparison γ o h m n M d) (hs : Summable (G γ))
    (u : RowData γ a h) (v : RowData γ b h) (t : Changes γ o m M J L D X Y)
    (ha : maxRadius (a-o) ≤ m) (hb : maxRadius (b-o) ≤ n)
    (f : Site → Counts H → Counts H → ℝ)
    (hf : ∀ y, PairObserves (fun e : H => innerSide o m e.val)
      (fun e : H => outerSide o M e.val) (f y)) (hz : ∀ y r l, |f y r l| ≤ Z) :
    |(∫ p, f p.1 (H.restrict (π := fun _ => ℕ) p.2)
        (H.restrict (π := fun _ => ℕ) p.2) ∂terminal D (X ∪ Y) a h) -
      ∫ p, f p.2.1 (H.restrict (π := fun _ => ℕ) p.1.2)
        (H.restrict (π := fun _ => ℕ) p.2.2)
          ∂(terminal J X a (fun _ => (chi γ)⁻¹)).prod (terminal L Y b h)| ≤ Z*d := by
  have hu := terminal_limit u t.both (X ∪ Y) (fun _ y r => f y r r)
    (fun y r => f y r r) (fun _ y r => hz y r r) (fun _ _ => tendsto_const_nhds)
  have hv := terminal_joint_limit (RowData.constant u.beta hs a) t.inner v t.outer X Y f hz
  apply le_of_tendsto (hu.sub hv).abs
  filter_upwards [q,eventually_site a,eventually_site b,eventually_window H] with S hS hx hy hh
  let x : S := ⟨a,hx⟩
  let y : S := ⟨b,hy⟩
  let Ψ := fun z : S => fun r l => f z.val (readCounts H S r) (readCounts H S l)
  have hΨ (z : S) : PairObserves (insideCut S o m) (outsideCut S o M) (Ψ z) := by
    intro r l r' l' hr hl
    simp only [Ψ, readCounts_eq hh]
    exact hf z.val _ _ _ _ (fun e he => hr ((embedding hh).edges e) he)
      (fun e he => hl ((embedding hh).edges e) he)
  have hcomp := hS _ _ _ _ _ (t.finite S) x y ha hb Z Ψ hΨ
    ((abs_nonneg _).trans (hz a 0 0)) (fun _ _ _ => hz _ _ _)
  rw [terminal_restrict S _ _ x,terminal_restrict S _ _ x]
  conv_lhs =>
    arg 1
    rhs
    arg 6
    ext w r
    rw [terminal_restrict S (profile L S) Y y]
  exact hcomp

end
end IsingLattice.Grid
