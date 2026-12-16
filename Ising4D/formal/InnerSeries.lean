import Ising4D.formal.RootMove

/-!
# Eliminating the exterior arm with the short current fixed

The input comparison controls an arbitrary function of the exterior
counts and the terminal once the short current is specified. When
the long arm is full, the price is just the full row error.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real
open scoped Classical

variable {S : Finset Site} {o : Site} {m M : ℕ} {β γ B C η ε ξ Z W R : ℝ}
variable {D J L : bonds S → ℝ} {X Y : Set S} {a : S} {h : Site → ℝ}
variable {w : AnnularSeries S o m M β γ B C}

def AnnularSeries.shortCharge (w : AnnularSeries S o m M β γ B C) (a : S) : ℝ :=
  w.α * ∑ i ∈ range w.k, ∑ z ∈ (w.b i).sites, (w.b i).weight z * G γ (z.val - a.val)

def AnnularSeries.innerExpansion (w : AnnularSeries S o m M β γ B C)
    (J : bonds S → ℝ) (X : Set S) (a : S) (H : Counts (bonds S) → ℝ) : ℝ :=
  w.α * ∑ i ∈ range w.k, ∑ z ∈ (w.b i).sites, (w.b i).weight z *
    shortIntegral (spinGraph S) J X a z
      (fun n => prefixWeight (spinGraph S) J (radiusAt S o) w.b w.T w.α i n * H n)

/-- Eliminate the long arm for each fixed short current. The factor
multiplying R is a spin sum independent of the depleted rows. -/
theorem AnnularSeries.inner_approx (w : AnnularSeries S o m M β γ B C)
    (q : TwoEnds S o m M γ J L D X Y) (a : S) (h : Site → ℝ)
    (hh : ∀ y, 0 ≤ h y)
    (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ) (H : Counts (bonds S) → ℝ)
    (hb : ∀ y n l, |Ψ y n l| ≤ Z) (hH : ∀ n, |H n| ≤ W)
    (he : ∀ i < w.k, ∀ z ∈ (w.b i).sites, ∀ n,
      |terminalObserve (spinGraph S) L Y z (fun y => h y.val) (fun y l => Ψ y n l) - H n| ≤ R) :
    |w.expansion J L X Y a h Ψ - w.innerExpansion J X a H| ≤ w.shortCharge a * R := by
  have hJ (e) := (q.arms.nonneg e).trans (q.arms.inner e)
  have hL (e) := (q.arms.nonneg e).trans (q.arms.outer e)
  rw [expansion,innerExpansion,shortCharge,← mul_sub,← sum_sub_distrib,
    abs_mul,abs_of_nonneg w.rate,mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ w.rate
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi'
  have hi := mem_range.mp hi'
  let P := prefixWeight (spinGraph S) J (radiusAt S o) w.b w.T w.α i
  have hP (n) : |P n| ≤ 1 := by
    have hf := prefixWeight_bounds (spinGraph S) J (radiusAt S o) w.b i
      hJ (fun j hj => w.positive j (hj.trans hi)) w.cap.le w.rate w.scaled n
    exact (abs_of_nonneg hf.1).trans_le hf.2
  rw [armAverage,← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z hz
  have hR := (abs_nonneg _).trans (he i hi z hz 0)
  rw [← mul_sub,abs_mul,abs_of_nonneg (w.positive i hi z hz),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (w.positive i hi z hz)
  apply (splitVisit_move (spinGraph S) J L X Y a z (fun y => h y.val) P Ψ H hJ hL
    (fun _ => hh _) hP hb hH (he i hi z hz)).trans
  exact mul_le_mul_of_nonneg_right (spin_corr_le S J γ hJ w.strength q.arms.bound_inner a z) hR

def AnnularSeries.innerPrice (w : AnnularSeries S o m M β γ B C)
    (a : S) (η ε ξ : ℝ) : ℝ :=
  w.expansionPrice η ε ξ + w.shortCharge a * η

theorem FullProfile.inner (p : FullProfile w a h η ε)
    (u : ReducedPrice w a h J X ξ) (q : TwoEnds S o m M γ J L D X Y)
    (H : Counts (bonds S) → ℝ) (ht : Observes (insideCut S o m) H)
    (hW : 0 ≤ W) (hH : ∀ n, |H n| ≤ W) :
    |terminalObserve (spinGraph S) J X a (fun y => h y.val) (fun _ => H) -
      w.innerExpansion J X a H| ≤ W * w.innerPrice a η ε ξ := by
  have hu : ReducedPrice w a h J (X ∪ ∅) ξ := by simpa
  have hb := p.expansion_error hu q.inner_only (fun _ n _ => H n)
    (fun _ n _ n' _ hn _ => ht n n' hn) hW (fun _ n _ => hH n)
  rw [Set.union_empty] at hb
  rw [AnnularSeries.innerPrice,mul_add]
  apply (abs_sub_le _ _ _).trans
  refine add_le_add hb ?_
  have he (i : ℕ) (hi : i < w.k) (z : S) (hz : z ∈ (w.b i).sites) (n : Counts (bonds S)) :
      |terminalObserve (spinGraph S) (fun _ => γ) ∅ z (fun y => h y.val)
        (fun _ _ => H n) - H n| ≤ W * η := by
    have eq := terminalObserve_const_mul (spinGraph S) (fun _ => γ) ∅ z
      (fun y => h y.val) (H n) (fun _ _ => 1)
    simp only [mul_one,terminalObserve_one] at eq
    rw [eq,← mul_sub_one,abs_mul]
    exact mul_le_mul (hH n) (p.mark i hi h (Or.inl rfl) z hz) (abs_nonneg _) hW
  rw [mul_left_comm W]
  exact w.inner_approx q.inner_only a h p.nonneg (fun _ n _ => H n) H
    (fun _ n _ => hH n) hH he

end
end IsingLattice
