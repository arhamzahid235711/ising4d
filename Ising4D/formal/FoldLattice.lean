import Ising4D.formal.FoldComparison
import Ising4D.formal.Reflection
import Ising4D.formal.ExitCriterion

/-!
# A dry cut in a symmetric free volume

Retain both directions of each bond of a finite test region B.
In a larger mirror-stable volume T sample a vacuum current and keep
the sites of B which do not reach the plane in the folded current.
The dry set in T may be larger. Ferromagnetic monotonicity gives the
inequality in the direction needed by the exit criterion.
-/

namespace IsingLattice
open IsingCurrent CurrentSwitch Finset
open scoped Classical
noncomputable section

namespace LatticeMirror

variable (R : LatticeMirror) {B T : Finset Site}

def folding (hs : R.Separates) (h : R.Closed T) :
    Folding (spinGraph T) (R.onSet h) where
  bond e := (R.exists_image h e).choose
  twice e := R.image_unique ((R.exists_image h _).choose_spec)
    (R.image_symm ((R.exists_image h e).choose_spec))
  ends e := by
    rcases (R.exists_image h e).choose_spec with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨Subtype.ext a,Subtype.ext b⟩
    · exact Or.inr ⟨Subtype.ext a,Subtype.ext b⟩
  separated e := by
    obtain ⟨i, hi⟩ := (mem_bonds.mp e.property).2
    have hx := hs e.val.1 i
    rw [← hi] at hx
    exact hx

end LatticeMirror

namespace FoldCut

variable {B T : Finset Site} {β : ℝ} {r : Mirror T}
  (D : Folding (spinGraph T) r)

/-- The cut has free boundary inside B. Only bonds with both ends in B count. -/
def arcs (B : Finset Site) : Finset (Site × Site) :=
  (B ×ˢ B).filter fun e => l1 (e.2-e.1) = 1

theorem mem_arcs {e : Site × Site} :
    e ∈ arcs B ↔ (e.1 ∈ B ∧ e.2 ∈ B) ∧ l1 (e.2-e.1) = 1 := by
  simp [arcs]

def cost (β : ℝ) (B A : Finset Site) : ℝ :=
  ∑ e ∈ arcs B, exitWeight A β e.1 e.2

def dry (B : Finset Site) (n : Counts (bonds T)) : Finset Site :=
  B.filter fun x => ∃ hx : x ∈ T, ¬D.touch n ⟨x,hx⟩

theorem dry_mem (n : Counts (bonds T)) (x : T) (hx : x.val ∈ B) :
    x.val ∈ dry D B n ↔ ¬D.touch n x := by
  simp [dry,hx,x.property]

theorem dry_sub (hBT : B ⊆ T) (n : Counts (bonds T)) : dry D B n ⊆ T :=
  (filter_subset _ _).trans hBT

theorem wet_exterior (n : Counts (bonds T)) :
    D.wet n ⊆ Simon.exterior T (dry D B n) := by
  intro x hx h
  obtain ⟨-,_,hc⟩ := mem_filter.mp h
  exact hc hx

def wetPrice (β : ℝ) (a x y : T) (n : Counts (bonds T)) :=
  if D.touch n y then remaining (spinGraph T) (fun _ => β) (D.wet n) a x else 0

theorem wetPrice_nonneg (hβ : 0 ≤ β) (a x y : T) (n : Counts (bonds T)) :
    0 ≤ wetPrice D β a x y n := by
  unfold wetPrice
  split
  · exact remaining_nonneg _ _ _ _ _ (fun _ => hβ)
  · exact le_rfl

theorem dry_price (hβ : 0 ≤ β) (hBT : B ⊆ T) (n : Counts (bonds T))
    (a x y : T) (ha : a.val = 0) (ha' : a.val ∈ dry D B n) (hy : y.val ∈ B) :
    exitWeight (dry D B n) β x.val y.val ≤ wetPrice D β a x y n := by
  rw [exitWeight]
  split
  · rename_i h
    have hw : D.touch n y := by
      by_contra hc
      exact h.2 ((dry_mem D n y hy).mpr hc)
    rw [wetPrice,if_pos hw,← ha,← Simon.remaining_eq (dry_sub D hBT n) β a x ha' h.1]
    exact remaining_antitone _ _ _ _ (fun _ => hβ) (wet_exterior D n)
  · exact wetPrice_nonneg D hβ _ _ _ _

theorem wet_summable (hβ : 0 ≤ β) (a x y : T) :
    Summable (fun n => W (spinGraph T) (fun _ => β) 0 n * wetPrice D β a x y n) := by
  have hw := W_nonneg (spinGraph T) (fun _ => β) 0 (fun _ => hβ)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n)
    (wetPrice_nonneg D hβ _ _ _ n)) (fun n => mul_le_mul_of_nonneg_left ?_ (hw n))
    ((summable_W (spinGraph T) (fun _ => β) 0).mul_right
      (correlation (spinGraph T) (fun _ => β) (pair a x)))
  unfold wetPrice
  split
  · exact remaining_le _ _ _ _ _ (fun _ => hβ)
  · exact correlation_nonneg _ _ _ (fun _ => hβ)

end FoldCut
end
end IsingLattice
