import Ising4D.formal.TrailGeometry

/-!
# Charging the missed local connections

Each large initial segment pays through distinct marked vertices,
regardless of the number of times the trail revisits them. The
continuation and the final neutral arm use their actual residual graph.
The short exception is a single event for the original law.
-/

namespace IsingCurrent.Trail

noncomputable section

open Finset Detector CurrentSwitch
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V] (G : Bonds E V) (J : E → ℝ)

theorem observe_cover_count (A : Bits V) (U : Finset V) {b : ℝ} (hb : 0 < b)
    (H P Q : Counts E → Prop) (L : Counts E → Set V) (hJ : ∀ e, 0 ≤ J e)
    (hc : ∀ n, G.boundary n = A → H n → P n ∨ Q n ∨ b ≤ windowCount U (L n)) :
    observe G J A (fun n => if H n then 1 else 0) ≤
      observe G J A (fun n => if P n then 1 else 0) +
      observe G J A (fun n => if Q n then 1 else 0) +
      (∑ v ∈ U, observe G J A (fun n => if v ∈ L n then 1 else 0)) / b := by
  have hs (F : Counts E → Prop) :
      Summable (fun n => W G J A n * (if F n then 1 else 0)) :=
    summable_observe _ _ _ _ (M := 1) fun n => by split <;> simp
  have ht (v : V) (_ : v ∈ U) := hs (fun n => v ∈ L n)
  simp only [observe_eq_tsum]
  rw [← Summable.tsum_finsetSum ht,← tsum_div_const,← (hs P).tsum_add (hs Q),
    ← ((hs P).add (hs Q)).tsum_add ((summable_sum ht).div_const _)]
  apply (hs H).tsum_le_tsum _ (((hs P).add (hs Q)).add ((summable_sum ht).div_const _))
  intro n
  have hw := W_nonneg G J A hJ n
  have h₁ : 0 ≤ W G J A n * (if P n then 1 else 0) := by split <;> simp [hw]
  have h₂ : 0 ≤ W G J A n * (if Q n then 1 else 0) := by split <;> simp [hw]
  rw [← mul_sum,← windowCount]
  have h₃ := div_nonneg (mul_nonneg hw (windowCount_nonneg U (L n))) hb.le
  by_cases hn : G.boundary n = A
  · by_cases h : H n
    · rw [if_pos h,mul_one]
      rcases hc n hn h with hp|hq|hl
      · rw [if_pos hp,mul_one]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right h₂) h₃
      · rw [if_pos hq,mul_one]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_left h₁) h₃
      · exact le_add_of_nonneg_of_le (add_nonneg h₁ h₂)
          ((le_div_iff₀ hb).mpr (mul_le_mul_of_nonneg_left hl hw))
    · rw [if_neg h,mul_zero]
      exact add_nonneg (add_nonneg h₁ h₂) h₃
  · simp [W,mass,hn]

variable [Fintype V]

theorem terminal_cover_count (S : Set V) (a : V) (h : V → ℝ)
    (U : Finset V) {b : ℝ} (hb : 0 < b)
    (H P Q : V → Counts E → Prop) (L : Counts E → Set V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ y, 0 ≤ h y)
    (hc : ∀ y n, G.boundary n = pair a y → H y n → P y n ∨ Q y n ∨ b ≤ windowCount U (L n)) :
    terminalObserve G J S a h (fun y n => if H y n then 1 else 0) ≤
      terminalObserve G J S a h (fun y n => if P y n then 1 else 0) +
      terminalObserve G J S a h (fun y n => if Q y n then 1 else 0) +
      (∑ v ∈ U, terminalObserve G J S a h (fun _ n => if v ∈ L n then 1 else 0)) / b := by
  simp only [terminalObserve_eq_sum]
  apply le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (observe_cover_count G J _ U hb (H y) (P y) (Q y) L hJ (hc y))
    (terminalWeight_nonneg hh S a y))
  simp only [mul_add,← mul_div_assoc,mul_sum,sum_add_distrib]
  simp only [div_eq_mul_inv,← sum_mul]
  exact le_of_eq (by rw [sum_comm (s := U)])

def missMass (S : Set V) (a : V) (h : V → ℝ) (r : V → ℕ) (M R : ℕ) : ℝ :=
  terminalObserve G J S a h (fun _ n => if Miss G n a r M R then 1 else 0)

/-- A finite weighted local path estimate. The hit price is uniform
in the inspected set D. The price of a leftover crossing is multiplied
by the full source row, including any deleted-label mask. -/
theorem miss_price (S : Set V) (a : V) (h : V → ℝ) (r : V → ℕ)
    (C : Cut) (R : ℕ) (U : Finset V) {b : ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ y, 0 ≤ h y) (hr : Height G r)
    (hm : C.l ≤ R) (hb : 0 < b) {δ μ : ℝ}
    (hoff : ∀ D, observe G (reduced D J) 0 (fun m =>
      if (Arms G r C m).Nonempty then 1 else 0) ≤ δ)
    (hhit : ∀ u ∈ U, ∀ D, (∑ y, terminalWeight h ∅ u y *
      supplementedHit G (reduced D J) {v | r v ≤ C.l} u y) ≤ μ) :
    missMass G J S a h r C.m R ≤
      terminalObserve G J S a h (fun _ n => if ReachesHeight G n U b a r R then 1 else 0) +
      terminalRow G J S a h * δ +
      (∑ u ∈ U, correlation G J (pair a u)) * μ / b := by
  refine le_trans (terminal_cover_count G J S a h U hb (fun _ n => Miss G n a r C.m R)
    (fun _ n => ReachesHeight G n U b a r R)
    (fun y n => After G a y (fun m => (Arms G r C m).Nonempty) n)
    (fun n => Returns G n a r C.l) hJ hh (fun y n => miss_cover G n a r hr C R hm U b y)) ?_
  apply add_le_add (add_le_add le_rfl (after_source_terminal G J hJ S a h hh _ hoff))
  rw [sum_mul]
  apply div_le_div_of_nonneg_right _ hb.le
  exact sum_le_sum fun u hu => after_hit_terminal G J hJ S {v | r v ≤ C.l} a u h hh
    (hhit u hu)

end
end IsingCurrent.Trail
