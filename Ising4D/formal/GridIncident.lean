import Ising4D.formal.GridJoint

/-!
# Incident reductions and strict exterior observations

The changed strengths can include bonds crossing either boundary.
The observed counts need both endpoints on the stated side. Real
radii are allowed, including two radii with the same integer part.
-/

namespace IsingLattice.Grid

noncomputable section

open IsingCurrent MeasureTheory Cylinder Cylinder.Modified
open scoped Classical

def interior (o : Site) (r : ℝ) (e : Edge) : Prop :=
  (maxRadius (e.val.1-o) : ℝ) ≤ r ∧ (maxRadius (e.val.2-o) : ℝ) ≤ r

def exterior (o : Site) (N : ℝ) (e : Edge) : Prop :=
  N < (maxRadius (e.val.1-o) : ℝ) ∧ N < (maxRadius (e.val.2-o) : ℝ)

structure PaperChanges (γ : ℝ) (o : Site) (r N : ℝ)
    (J L D : Edge → ℝ) (X Y : Set Site) : Prop where
  inner : Reduced γ J
  outer : Reduced γ L
  overlap : ∀ e, D e = min (J e) (L e)
  inner_strength : ∀ e, exterior o r e → J e = γ
  outer_strength : ∀ e, interior o N e → L e = γ
  inner_mask : ∀ x ∈ X, (maxRadius (x-o) : ℝ) ≤ r
  outer_mask : ∀ y ∈ Y, N < (maxRadius (y-o) : ℝ)

variable {γ r N Z d : ℝ} {o a b : Site} {n : ℕ} {h : Site → ℝ}
variable {J L D : Edge → ℝ} {X Y : Set Site}

theorem height_step (o : Site) (e : Edge) :
    maxRadius (e.val.1-o) ≤ maxRadius (e.val.2-o) + 1 ∧
    maxRadius (e.val.2-o) ≤ maxRadius (e.val.1-o) + 1 := by
  have h₁ : maxRadius (e.val.2-e.val.1) ≤ 1 :=
    (maxRadius_le_l1 _).trans_eq ((nearest _ _).mpr (Or.inl e.property))
  have h₂ : maxRadius (e.val.1-e.val.2) ≤ 1 := by rwa [maxRadius_symm]
  exact ⟨(maxRadius_triangle _ e.val.2 _).trans (Nat.add_le_add_left h₂ _),
    (maxRadius_triangle _ e.val.1 _).trans (Nat.add_le_add_left h₁ _)⟩

theorem PaperChanges.restrict (t : PaperChanges γ o r N J L D X Y)
    (hr : 0 ≤ r) (hN : 1 ≤ N) :
    Changes γ o (⌊r⌋₊+1) (⌊N⌋₊-1) J L D X Y := by
  have hN' := zero_le_one.trans hN
  have hn : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN)
  refine ⟨t.inner,t.outer,t.overlap,?_,?_,?_,?_⟩
  · intro e he
    unfold innerSide at he
    have h := (height_step o e).1
    exact t.inner_strength e ⟨(Nat.floor_lt hr).mp (by omega),
      (Nat.floor_lt hr).mp (by omega)⟩
  · intro e he
    unfold outerSide at he
    have h := (height_step o e).2
    exact t.outer_strength e ⟨(Nat.le_floor_iff hN').mp (by omega),
      (Nat.le_floor_iff hN').mp (by omega)⟩
  · exact fun x hx => (Nat.le_floor (t.inner_mask x hx)).trans (Nat.le_succ _)
  · exact fun y hy => lt_of_le_of_lt (Nat.sub_le _ _) ((Nat.floor_lt hN').mpr (t.outer_mask y hy))

theorem Comparison.incident (q : Comparison γ o h (⌊r⌋₊+1) n (⌊N⌋₊-1) d)
    (hs : Summable (G γ)) (u : RowData γ a h) (v : RowData γ b h)
    (t : PaperChanges γ o r N J L D X Y) (hr : 1 ≤ r) (hN : r < N)
    (ha : (maxRadius (a-o):ℝ) ≤ r) (hb : maxRadius (b-o) ≤ n)
    (f : Site → Counts Edge → Counts Edge → ℝ)
    (hf : Measurable (fun p : EndpointSpace => f p.1 p.2 p.2))
    (hw : ∀ y, PairObserves (interior o r) (exterior o N) (f y))
    (hz : ∀ y r l, |f y r l| ≤ Z) :
    |(∫ p, f p.1 p.2 p.2 ∂terminal D (X ∪ Y) a h) -
      ∫ p, f p.2.1 p.1.2 p.2.2
        ∂(terminal J X a (fun _ => (chi γ)⁻¹)).prod (terminal L Y b h)| ≤ Z*d := by
  have hr' := zero_le_one.trans hr
  exact q.jointOn hs u v (t.restrict hr' (hr.trans hN.le))
    ((Nat.le_floor ha).trans (Nat.le_succ _)) hb
    (I := interior o r) (O := exterior o N)
    (fun _ he => (Nat.le_floor he.1).trans (Nat.le_succ _))
    (fun _ he => lt_of_le_of_lt (Nat.sub_le _ _) ((Nat.floor_lt (hr'.trans hN.le)).mpr he.1))
    (fun _ he hi => not_lt.mpr (hi.1.trans hN.le) he.1) f hf hw hz

end
end IsingLattice.Grid
