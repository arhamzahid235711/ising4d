import Ising4D.formal.AnnularSeries

/-!
# Expansion of the full joint tested measure on a reduced graph

This is the finite comparison through (gapinsert). A single test can
read both restrictions and the actual endpoint. All earlier supplements
are restored to the short graph here. The expansion error includes
their total price and the earlier residual bound.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real
open scoped Classical

variable {S : Finset Site} {o : Site} {m M : ℕ} {β γ B C η ε ξ Z : ℝ}
variable {D J L : bonds S → ℝ} {X Y : Set S} {a : S} {h : Site → ℝ}
variable {w : AnnularSeries S o m M β γ B C}

theorem restored_arm_mass (q : TwoEnds S o m M γ J L D X Y)
    (i : ℕ) (hi : i < w.k)
    (u : BandBudget S o a β γ B C w.T D (X ∪ Y) (w.b i) h) :
    (∑ z ∈ (w.b i).sites, (w.b i).weight z *
      armMass (spinGraph S) J L X Y a z (fun y => h y.val)) ≤ u.Q * (u.F + u.δ) := by
  have hJ (e) := (q.arms.nonneg e).trans (q.arms.inner e)
  have hL (e) := (q.arms.nonneg e).trans (q.arms.outer e)
  have hp := add_nonneg (u.terminal.base_nonneg w.strength) u.terminal.delta_nonneg
  apply le_trans _ (mul_le_mul_of_nonneg_right u.short hp)
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  rw [mul_assoc,armMass]
  apply mul_le_mul_of_nonneg_left _ (w.positive i hi _ hz)
  have hrow := u.terminal.finite_le w.strength S L hL q.arms.bound_outer Y z
    (by have := u.geometry.upper_bound z hz; omega)
  have hm : terminalWeight (fun _ => 1) X a z ≤ 1 := by unfold terminalWeight; split <;> simp
  have hg := (mul_le_of_le_one_left (correlation_nonneg _ _ _ hJ) hm).trans
    (spin_corr_le S J γ hJ w.strength q.arms.bound_inner a z)
  exact mul_le_mul hg hrow (terminalRow_nonneg _ _ _ _ _ hL (fun _ => u.terminal.nonneg _))
    (G_nonneg w.strength _)

theorem earlier_change (q : TwoEnds S o m M γ J L D X Y)
    (i : ℕ) (hi : i < w.k)
    (u : BandBudget S o a β γ B C w.T D (X ∪ Y) (w.b i) h)
    (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ)
    (hZ : 0 ≤ Z) (hb : ∀ y n k, |Ψ y n k| ≤ Z) :
    |(∑ z ∈ (w.b i).sites, (w.b i).weight z *
      splitVisit (spinGraph S) J L X Y a z (fun y => h y.val)
        (fun y _ n k => prefixWeight (spinGraph S) D (radiusAt S o) w.b w.T w.α i n * Ψ y n k)) -
        w.armAverage J L X Y a h i Ψ| ≤
      Z * ((i:ℝ) * gapError B C w.r M * (u.Q * (u.F + u.δ))) := by
  let e := (i:ℝ) * gapError B C w.r M
  have he : 0 ≤ e := mul_nonneg (Nat.cast_nonneg _) w.cuts.outer.error_nonneg
  have hJ (f) := (q.arms.nonneg f).trans (q.arms.inner f)
  have hL (f) := (q.arms.nonneg f).trans (q.arms.outer f)
  have hw (j) (hj : j < i) := w.positive j (hj.trans hi)
  let P := fun H => prefixWeight (spinGraph S) H (radiusAt S o) w.b w.T w.α i
  have hp (H : bonds S → ℝ) (hH : ∀ e, 0 ≤ H e) (y n k) :
      |P H n * Ψ y n k| ≤ Z := by
    have h' := prefixWeight_bounds (spinGraph S) H (radiusAt S o)
      w.b i hH hw w.cap.le w.rate w.scaled n
    rw [abs_mul,abs_of_nonneg h'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h'.2).trans (hb y n k)
  have hd (y n k) : |P D n * Ψ y n k - P J n * Ψ y n k| ≤ e * Z := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul (q.prefix_change w.cuts w.upper i hi.le hw w.cap.le w.rate w.scaled n)
      (hb y n k) (abs_nonneg _) he
  have hsum := mul_le_mul_of_nonneg_left (restored_arm_mass q i hi u) (mul_nonneg he hZ)
  apply le_trans _ (hsum.trans_eq (by unfold e; ring))
  rw [AnnularSeries.armAverage,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z hz
  rw [← mul_sub,abs_mul,abs_of_nonneg (w.positive i hi z hz),mul_left_comm (e*Z)]
  exact mul_le_mul_of_nonneg_left
    (splitVisit_contrast (spinGraph S) J L X Y a z (fun y => h y.val)
      _ _ hJ hL (fun _ => u.terminal.nonneg _) (hp D q.arms.nonneg) (hp J hJ) hd)
    (w.positive i hi z hz)

/-- One complete insertion at the specified band. -/
theorem ReducedPrice.insert (p : ReducedPrice w a h D (X ∪ Y) ξ)
    (q : TwoEnds S o m M γ J L D X Y) (i : ℕ) (hi : i < w.k)
    (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ)
    (ht : ∀ y, PairObserves (insideCut S o m) (outsideCut S o M) (Ψ y))
    (hZ : 0 ≤ Z) (hb : ∀ y n k, |Ψ y n k| ≤ Z) :
    |prefixLoad (spinGraph S) D (X ∪ Y) a (fun y => h y.val)
        (radiusAt S o) w.b w.T w.α i (fun y n => Ψ y n n) -
      w.armAverage J L X Y a h i Ψ| ≤ Z * ξ := by
  obtain ⟨u,hu⟩ := p i hi
  have ht' (y : S) :
      PairObserves (insideCut S o (w.b i).inner) (outsideCut S o (w.b i).outer) (Ψ y) := by
    intro n k n' k' hn hk
    exact ht y n k n' k' (fun e he => hn e (le_trans he (w.cuts.starts i hi)))
      (fun e he => hk e (lt_trans ((w.cuts.ends i hi).trans_lt w.cuts.outer.lt) he))
  have hi' := prefix_test w.b i u w.strength w.upper w.cap w.rate w.scaled
    (q.at_band w.cuts i hi) (fun _ => le_rfl) (fun j hj => w.positive j (hj.trans hi))
    (w.order i hi) Ψ ht' hZ hb
  apply le_trans _ (mul_le_mul_of_nonneg_left hu hZ)
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add hi' (earlier_change q i hi u Ψ hZ hb))

/-- The restored expansion for arbitrary joint tests, with all errors
measured in the original mass units. -/
theorem FullProfile.expansion_error (p : FullProfile w a h η ε)
    (u : ReducedPrice w a h D (X ∪ Y) ξ) (q : TwoEnds S o m M γ J L D X Y)
    (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ)
    (ht : ∀ y, PairObserves (insideCut S o m) (outsideCut S o M) (Ψ y))
    (hZ : 0 ≤ Z) (hb : ∀ y n l, |Ψ y n l| ≤ Z) :
    |terminalObserve (spinGraph S) D (X ∪ Y) a (fun y => h y.val) (fun y n => Ψ y n n) -
      w.expansion J L X Y a h Ψ| ≤ Z * w.expansionPrice η ε ξ := by
  let F := fun y n => Ψ y n n
  have hF (y n) : |F y n| ≤ Z := hb y n n
  have ht' := prefixObserve_telescope (spinGraph S) D (X ∪ Y) a (fun y => h y.val)
    (radiusAt S o) w.b w.k F q.arms.nonneg w.positive w.cap.le w.rate w.scaled hF
  have hr := (prefixObserve_abs (spinGraph S) D (X ∪ Y) a (fun y => h y.val)
    (radiusAt S o) w.b w.k F q.arms.nonneg (fun y => p.nonneg _) w.positive
    w.cap.le w.rate w.scaled hF).trans
      (mul_le_mul_of_nonneg_right (p.depleted_residual q) hZ)
  rw [ht',AnnularSeries.expansion,add_sub_assoc,← mul_sub,← sum_sub_distrib,
    AnnularSeries.expansionPrice,mul_add,mul_comm Z (w.residualPrice η ε)]
  apply (abs_add_le _ _).trans
  refine add_le_add hr ?_
  rw [abs_mul,abs_of_nonneg w.rate]
  have hs : ∑ _ ∈ range w.k, Z * ξ = w.k * (Z * ξ) := by simp
  apply le_trans _ (show w.α * (∑ _ ∈ range w.k, Z * ξ) ≤ _ from
    le_of_eq (by rw [hs]; ring))
  apply mul_le_mul_of_nonneg_left _ w.rate
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i hi => u.insert q i (mem_range.mp hi) Ψ ht hZ hb)

end
end IsingLattice
