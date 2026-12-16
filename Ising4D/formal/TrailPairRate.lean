import Ising4D.formal.TrailRate
import Ising4D.formal.TrailPair
import Ising4D.formal.ClearPrice
import Ising4D.formal.BondCovariance

/-!
# Localisation of the sum component with two terminal weights

The two colours can have different graphs outside the common belt.
The scale U bounds all contacts considered before applying the two
single-current estimates. The further scale m is used to bound returns.
An independent sourceless current is the repeated-label special case.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Detector Trail Finset
open scoped Classical

variable {β B I F H : ℝ} {M U m N : ℕ}

def pathCut (g : GapScale β B I M U) (h : U ≤ N) : Cut where
  m := 0
  l := M
  u := 2*M
  v := U/2
  M := U
  R := N
  ml := g.small.pos
  lu := by omega
  uv := by have := g.gap; omega
  vM := by omega
  MR := h

def pairPathRate (B I : ℝ) (M U m N : ℕ) : ℝ :=
  2 * localPathRate B I U m N + gapError B I M U

theorem detnear_pair (g : GapScale β B I M U) (f : GapScale β B I U m)
    (hN : CrossingReady β B N) (hm : 16*m ≤ N)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hk : ∀ e, 0 ≤ k e) (hvk : ∀ e, k e ≤ β)
    (hjk : ∀ e, ¬ belt (spinGraph S) (radiusAt S o) M U e → j e = k e)
    (a : S) (ha : 8 * radiusAt S o a ≤ N)
    (X Y : Set S) (h l : S → ℝ) (hh : ∀ x, 0 ≤ h x) (hl : ∀ y, 0 ≤ l y)
    (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hx : ∀ z, radiusAt S o z ≤ 2*N → terminalRow (spinGraph S) j ∅ z h ≤ F)
    (hy : ∀ z, radiusAt S o z ≤ 2*N → terminalRow (spinGraph S) k ∅ z l ≤ H) :
    pairMissMass (spinGraph S) j k X Y a h l (radiusAt S o) M N ≤
      F * H * pairPathRate B I M U m N := by
  let D := pathCut g (show U ≤ N by have := f.lt; omega)
  have hb := (terminalRow_mono (spinGraph S) j j ∅ X a h hj le_rfl
    (Set.empty_subset X) hh).trans (hx a (by omega))
  have hc := (terminalRow_mono (spinGraph S) k k ∅ Y a l hk le_rfl
    (Set.empty_subset Y) hl).trans (hy a (by omega))
  exact pair_miss_capped (spinGraph S) j k X Y a h l (radiusAt S o) D hj hk hh hl
    (radiusAt_height S o)
    (fun x y => clear_price (C := D) g rfl rfl S o j k hj hub hk hvk hjk a x a y)
    g.error_nonneg (localPathRate_nonneg f hN) hb hc
    (detnear_single f hN hm S o j j hj le_rfl hub a ha X h hh hF hx)
    (detnear_single f hN hm S o k k hk le_rfl hvk a ha Y l hl hH hy)

/-- The source-free supplement has no terminal mask of its own. -/
def supplementedMiss (S : Finset Site) (o : Site) (j : bonds S → ℝ)
    (X : Set S) (a : S) (h : S → ℝ) (M N : ℕ) : ℝ :=
  ∑ x, terminalWeight h X a x *
    pairW (spinGraph S) j j (pair a x) 0
      (eventTest (fun n m => Miss (spinGraph S) (n+m) a (radiusAt S o) M N))

theorem supplementedMiss_eq (S : Finset Site) (o : Site) (j : bonds S → ℝ)
    (X : Set S) (a : S) (h : S → ℝ) (M N : ℕ) :
    supplementedMiss S o j X a h M N =
      pairMissMass (spinGraph S) j j X ∅ a h (fun y => if y = a then 1 else 0)
        (radiusAt S o) M N := by
  unfold supplementedMiss pairMissMass
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · simp [terminalWeight]
  · intro y _ hy
    simp [terminalWeight,hy]

theorem point_row (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (a z : S) :
    terminalRow (spinGraph S) j ∅ z (fun y => if y = a then 1 else 0) ≤ 1 := by
  rw [terminalRow_eq_sum,sum_eq_single_of_mem a (mem_univ a)]
  · simpa [terminalWeight] using correlation_le_one (spinGraph S) j (pair z a) hj
  · intro y _ hy
    simp [terminalWeight,hy]

theorem detnear_supplemented (g : GapScale β B I M U) (f : GapScale β B I U m)
    (hN : CrossingReady β B N) (hm : 16*m ≤ N)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (a : S) (ha : 8 * radiusAt S o a ≤ N)
    (X : Set S) (h : S → ℝ) (hh : ∀ x, 0 ≤ h x) (hF : 0 ≤ F)
    (hx : ∀ z, radiusAt S o z ≤ 2*N → terminalRow (spinGraph S) j ∅ z h ≤ F) :
    supplementedMiss S o j X a h M N ≤ F * pairPathRate B I M U m N := by
  rw [supplementedMiss_eq]
  simpa only [mul_one] using detnear_pair g f hN hm S o j j hj hub hj hub
    (fun _ _ => rfl) a ha X ∅ h (fun y => if y = a then 1 else 0) hh
    (by intro y; by_cases he : y = a <;> simp [he]) hF zero_le_one hx (fun z _ => point_row S j hj a z)

end
end IsingLattice
