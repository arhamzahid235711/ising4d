import Ising4D.formal.PairCover
import Ising4D.formal.PartitionGap
import Ising4D.formal.Stray

/-!
# Cost of an unmarked crossing at an arbitrary centre

A crossing unvisited by either source component is charged by the
neutral count. Shifting to the origin uses zero extension of both
couplings. Both source factors are retained before any label sum.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Detector Trail Finset
open scoped Classical

variable {β B I : ℝ} {C : Cut}

theorem clear_price_zero (g : GapScale β B I C.l C.M)
    (hu : C.u = 2*C.l) (hv : C.v = C.M/2)
    (S : Finset Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hk : ∀ e, 0 ≤ k e) (hvk : ∀ e, k e ≤ β)
    (hjk : ∀ e, ¬ belt (spinGraph S) (spinRadius S) C.l C.M e → j e = k e)
    (a x b y : S) :
    pairW (spinGraph S) j k (pair a x) (pair b y)
        (eventTest (fun n m => ¬Clear (spinGraph S) (spinRadius S) C a b n m)) ≤
      correlation (spinGraph S) j (pair a x) * correlation (spinGraph S) k (pair b y) *
        gapError B I C.l C.M := by
  apply le_trans _ (neutral_rate g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared
    C.l C.M g.small g.large g.gap S j k hj hub hk hvk hjk a x b y)
  rw [← hu,← hv]
  apply pairW_mono _ _ _ _ _ hj hk (eventTest_bound _) (neutralCount_bound _ _ _ _ _ _ _)
  intro n m _ _
  unfold eventTest
  split
  · exact not_clear_count (spinGraph S) (spinRadius S) C a x b y n m (by assumption)
  · exact neutralCount_nonneg _ _ _ _ _ _ _ _ _

theorem clear_price (g : GapScale β B I C.l C.M)
    (hu : C.u = 2*C.l) (hv : C.v = C.M/2)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hk : ∀ e, 0 ≤ k e) (hvk : ∀ e, k e ≤ β)
    (hjk : ∀ e, ¬ belt (spinGraph S) (radiusAt S o) C.l C.M e → j e = k e)
    (a x b y : S) :
    pairW (spinGraph S) j k (pair a x) (pair b y)
        (eventTest (fun n m => ¬Clear (spinGraph S) (radiusAt S o) C a b n m)) ≤
      correlation (spinGraph S) j (pair a x) * correlation (spinGraph S) k (pair b y) *
        gapError B I C.l C.M := by
  let T := S.map (shift (-o))
  let f := spinShiftInclusion S (-o)
  have hrad (v : S) : spinRadius T (f.vertices v) = radiusAt S o v := by
    unfold radiusAt
    rw [sub_eq_add_neg]
    rfl
  have hp := pad_range f.edges j β g.top_nonneg hj hub
  have hq := pad_range f.edges k β g.top_nonneg hk hvk
  have hag (e) (he : ¬ belt (spinGraph T) (spinRadius T) C.l C.M e) :
      pad f.edges j e = pad f.edges k e := by
    by_cases hi : e ∈ Set.range f.edges
    · obtain ⟨u,rfl⟩ := hi
      rw [pad_image,pad_image]
      apply hjk
      simpa only [belt,below,above,f.left,f.right,hrad] using he
    · rw [pad_out _ _ _ hi,pad_out _ _ _ hi]
  have ha := clear_price_zero g hu hv T (pad f.edges j) (pad f.edges k)
    (fun e => (hp e).1) (fun e => (hp e).2) (fun e => (hq e).1) (fun e => (hq e).2)
    hag (f.vertices a) (f.vertices x) (f.vertices b) (f.vertices y)
  rw [← pad_pair,← pad_pair,f.pairW_pad,f.correlation_pad,f.correlation_pad] at ha
  apply le_trans _ ha
  refine pairW_mono _ _ _ _ _ hj hk (eventTest_bound _)
    (fun n m => eventTest_bound _ (pad f.edges n) (pad f.edges m)) ?_
  intro n m _ _
  unfold eventTest
  split
  next h =>
    rw [if_pos (mt (clear_pad f _ _ hrad _ _ _ n m) h)]
  · split <;> simp

end
end IsingLattice
