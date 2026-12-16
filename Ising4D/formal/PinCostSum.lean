import Ising4D.formal.PinObstacle
import Ising4D.formal.MarkTotals

/-!
# Three separate costs for the pin extension

The full shifted tail multiplies the retained price. The two geometric
exceptions are summed at the raw spin cost. A random obstacle pays its
own shifted weight, with no normalization by the probability of
avoiding a set of holes.
-/

namespace IsingLattice.Charges
noncomputable section
open Finset IsingCurrent CurrentSwitch Price Detector ConnectedHit Narrow
open scoped Classical

variable {S : Finset Site} {γ J E : ℝ} {l N : ℕ}
  {a b z v x : S} {P : Set S} {j : bonds S → ℝ} {h f : S → ℝ}

def beyond (S : Finset Site) (l : ℕ) := S.filter (fun v => l < maxRadius v)

theorem beyond_mem {u : Site} (hu : u ∈ beyond S l) : l < maxRadius u :=
  (mem_filter.mp hu).2

theorem beyond_sum (S : Finset Site) (l : ℕ) (F : Site → ℝ) :
    (∑ v ∈ {u : S | l < spinRadius S u}.toFinset, F v.val) =
      ∑ v ∈ beyond S l, F v := by
  unfold beyond
  rw [← mark_filter S (fun v => l < maxRadius v) F,← sum_filter]
  congr 1
  ext v
  simp [spinRadius]

theorem obstacles_sum (γ : ℝ) (x : Site) (l N : ℕ) (P : Set S) :
    shiftedObstacles γ x l N P =
      ∑ v ∈ beyond S l, shiftedPair γ x v * if pinObstacle P v N then 1 else 0 := by
  rw [shiftedObstacles,beyond,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : maxRadius v ≤ l
  · simp [maxRadius_le.mp hv,not_lt.mpr hv]
  · simp [mt maxRadius_le.mpr hv,lt_of_not_ge hv]

theorem sum_shifted_between (q : RootBound γ J) (hs : Summable (G γ))
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (hz : z.val = 0) (h₀ : ∀ u, 0 ≤ h u) (hh : h ≤ atPin γ z x) (hf : PalmRule S γ f)
    (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1) (hE : 0 ≤ E)
    (good : Site → Prop)
    (hit : ∀ v : S, l+N < spinRadius S v → good v.val → ¬pinObstacle P v.val N →
      pairAt (spinGraph S) j a b h f {u | spinRadius S u ≤ l} {u | l < spinRadius S u} v ≤
        shiftedPair γ x.val v.val * E) :
    Price.between (spinGraph S) j a b h f {u | spinRadius S u ≤ l} {u | l < spinRadius S u} ≤
      shiftedTail γ x.val l * E +
        (∑ v ∈ beyond S l, if good v then 0 else rawShift γ x.val a.val b.val v) +
        (∑ v ∈ beyond S l, if maxRadius v ≤ l+N then rawShift γ x.val a.val b.val v else 0) +
        J^2 * shiftedObstacles γ x.val l N P := by
  have hγ := q.temp.le
  have hV := shiftedTail_finite hγ hs x.val l (beyond S l) (fun _ hv => beyond_mem hv)
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hV hE) le_rfl) le_rfl) le_rfl)
  rw [between_eq_sum,obstacles_sum,← beyond_sum,← beyond_sum,← beyond_sum,← beyond_sum,
    sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply (show ∀ A B : Finset S, A = B → ∀ F G : S → ℝ, (∀ v ∈ A, F v ≤ G v) → (∑ x ∈ A, F x) ≤ ∑ x ∈ B, G x from
    fun A B hab F G h => by subst B; exact Finset.sum_le_sum h)
  · ext x; simp
  intro v hv
  have hp := mul_nonneg (shiftedPair_nonneg hγ x.val v.val) hE
  have hr := raw_between_pin hγ hs hj hub hz h₀ hh hf a b v
    {u | spinRadius S u ≤ l} {u | l < spinRadius S u}
  have ht := rawShift_nonneg hγ x.val a.val b.val v.val
  have h₁ : 0 ≤ (if good v.val then 0 else rawShift γ x.val a.val b.val v.val) :=
    ite_nonneg le_rfl ht
  have h₂ : 0 ≤ (if maxRadius v.val ≤ l+N then rawShift γ x.val a.val b.val v.val else 0) :=
    ite_nonneg ht le_rfl
  have h₃ : 0 ≤ J^2 * (shiftedPair γ x.val v.val * if pinObstacle P v.val N then 1 else 0) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (shiftedPair_nonneg hγ _ _) (by split <;> norm_num))
  by_cases hg : good v.val
  · by_cases hv : maxRadius v.val ≤ l+N
    · rw [if_pos hv]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (add_nonneg hp h₁) hr) h₃
    · by_cases ho : pinObstacle P v.val N
      · rw [if_pos ho,mul_one,mul_comm (J^2)]
        exact le_add_of_nonneg_of_le (add_nonneg (add_nonneg hp h₁) h₂)
          (hr.trans (rawShift_le q ha hb _ _))
      · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
          (hit v (lt_of_not_ge hv) hg ho) h₁) h₂) h₃
  · rw [if_neg hg]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hp hr) h₂) h₃

end
end IsingLattice.Charges
