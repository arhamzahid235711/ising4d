import Ising4D.formal.PriceProduct
import Ising4D.formal.SpinGap

/-!
# The one-current price inputs on the actual finite lattice

The two restoration errors in equation (Kapprox) add. The short and
long observed regions may have different centres and scale pairs.
The quantitative product comparison uses the spin and series inputs
of spin_gap, with both terminal masks left in force.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Price
open scoped Classical

variable {S : Finset Site} {o : Site} {m M m' : ℕ}
variable {β γ B C β' B' C' η ε κ d U : ℝ}
variable {D J L : bonds S → ℝ} {X Y : Set S} {a b : S} {h hstar : Site → ℝ}
variable {w : AnnularSeries S o m M β γ B C} {v : AnnularSeries S o m' M β' γ B' C'}

theorem GapScale.restore (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ) (I O : bonds S → Prop)
    (hk : ∀ e, 0 ≤ k e) (hkj : k ≤ j) (hub : ∀ e, j e ≤ β)
    (ho : ∀ e, ¬O e → k e = j e) (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O) :
    Restore (spinGraph S) j k I (gapError B C m M) :=
  ⟨hk,hkj,fun e he => ho e (hio.disjoint g.lt e he),
    sub_le_comm.mp (g.partial_defect S o j k I O hk hkj hub ho hio).1⟩

theorem GapScale.restore_union {n N : ℕ} (g : GapScale β B C m M)
    (g' : GapScale β B C n N)
    (S : Finset Site) (o z : Site) (j k : bonds S → ℝ) (I H O : bonds S → Prop)
    (hk : ∀ e, 0 ≤ k e) (hkj : k ≤ j) (hub : ∀ e, j e ≤ β)
    (ho : ∀ e, ¬O e → k e = j e)
    (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O)
    (hho : SpansGap (spinGraph S) (radiusAt S z) n N H O) :
    Restore (spinGraph S) j k (fun e => I e ∨ H e)
      (gapError B C m M + gapError B C n N) := by
  apply (g.restore S o j k I O hk hkj hub ho hio).union
  apply g'.restore S z _ _ H O (eraseBonds_nonneg I k hk) _ _ _ hho
  · intro e
    by_cases he : I e
    · simp [eraseBonds,replaceOn,he]
    · simpa [eraseBonds,replaceOn,he] using hkj e
  · intro e
    by_cases he : I e
    · simpa [eraseBonds,replaceOn,he] using g.top_nonneg
    · simpa [eraseBonds,replaceOn,he] using hub e
  · intro e he
    simp [eraseBonds,replaceOn,ho e he]

theorem spin_product (q : TwoEnds S o m M γ J L D X Y) (hc : ChainCounts S γ)
    (hk : 0 ≤ κ) (t : RowTolerance S γ o w.r h κ) (t' : RowTolerance S γ o w.r hstar κ)
    (tv : RowTolerance S γ o v.r h κ)
    (p : SpinProfile w a h η ε) (p' : SpinProfile w a hstar η ε)
    (marks : ∀ i < w.k, ∀ z ∈ (w.b i).sites, SpinProfile v z h η ε)
    (finish : SpinProfile v b h η ε)
    (s : SeriesRate w (κ+η) ε d U) (sv : SeriesRate v (κ+η) ε d U) :
    ProductGap (spinGraph S) D J L a b
      (terminalWeight (fun y : S => h y.val) (X ∪ Y) a)
      (terminalWeight (fun y : S => hstar y.val) X a)
      (terminalWeight (fun y : S => h y.val) Y b)
      (insideCut S o m) (outsideCut S o M) (121 * U^4 * d) := by
  intro Z hZ F hr hf
  have hh := spin_gap q hc hk t t' tv p p' marks finish s sv (fun _ => F) (fun _ => hr)
    hZ (fun _ n l => (abs_of_nonneg (hf n l).1).trans_le (hf n l).2)
  simp only [test_terminal]
  rw [add_comm]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans hh)

/-- A fixed terminal gets the original denominator centred at a on
every volume containing both end labels. -/
theorem fixed_pin (γ : ℝ) (a y : S) (X : Set S) (ha : a ∉ X) (hy : y ∉ X) :
    terminalWeight (fun z : S => fixedWeight γ a.val y.val z.val) X a =
      pin y (G γ (y.val - a.val)) := by
  funext x
  by_cases hx : x = y
  · subst x
    simp [terminalWeight,fixedWeight,pin,ha,hy]
  · have hv : x.val ≠ y.val := fun h => hx (Subtype.ext h)
    simp [terminalWeight,fixedWeight,pin,hx,hv]

/-- A terminal-centred product bound applies to the *opposite* reading
of the same two-source current. -/
theorem reverse_pin (hγ : 0 ≤ γ) (a y : S) :
    terminalWeight (fun z : S => fixedWeight γ y.val a.val z.val) ∅ y =
      pin a (G γ (y.val - a.val)) := by
  rw [fixed_pin _ _ _ _ (by simp) (by simp),← neg_sub y.val a.val,G_neg hγ]

end
end IsingLattice
