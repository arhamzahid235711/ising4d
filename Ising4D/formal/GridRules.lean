import Ising4D.formal.GridDraw

/-!
# The stated endpoint rules, with Euclidean tilt vectors

The tilt denominator is the full-lattice sum at the chosen centre.
No comparison between it and χ from above is needed. A factor eight
in a fixed parameter permits rounding N up as well as the conversion
from the Euclidean norm to the dual of the max norm.
-/

namespace IsingLattice.Grid

noncomputable section

open Finset Real
open scoped Classical

def linearTilt (v : Fin 4 → ℝ) : Site →+ ℝ where
  toFun z := ∑ i, v i * z i
  map_zero' := by simp
  map_add' z w := by simp [mul_add,sum_add_distrib]

def euclidean (v : Fin 4 → ℝ) : ℝ := √(∑ i, (v i)^2)

theorem linearTilt_bound (v : Fin 4 → ℝ) (z : Site) :
    |linearTilt v z| ≤ 4 * euclidean v * maxRadius z := by
  change |∑ i, v i * z i| ≤ _
  calc
    _ ≤ ∑ i, |v i * z i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, euclidean v * maxRadius z := by
      refine sum_le_sum fun i hi => ?_
      have hu : |v i| ≤ euclidean v := by
        rw [← sqrt_sq_eq_abs]
        exact sqrt_le_sqrt (single_le_sum (fun _ _ => sq_nonneg _) hi)
      have hz : |(z i : ℝ)| ≤ maxRadius z := by
        rw [← Int.cast_abs, ← Int.cast_natAbs]
        exact_mod_cast le_sup (f := fun j => (z j).natAbs) hi
      rw [abs_mul]
      exact mul_le_mul hu hz (abs_nonneg _) ((abs_nonneg _).trans hu)
    _ = _ := by simp [mul_assoc]

/-- λ ranges over genuine Euclidean four-vectors. The profile h
is centred at o, including when the observation uses a moved root. -/
def PaperRule (γ : ℝ) (o : Site) (N c₀ C₀ : ℝ) (h : Site → ℝ) : Prop :=
  (∃ y : Site, N ≤ maxRadius (y-o) ∧
    c₀ * (1+(maxRadius (y-o):ℝ))^(-2:ℤ) * log (2+(maxRadius (y-o):ℝ))^(-C₀) ≤
      G γ (y-o) ∧ h = fixedWeight γ o y) ∨
  h = (fun _ => (chi γ)⁻¹) ∨
  (∃ v : Fin 4 → ℝ, euclidean v * N ≤ C₀ ∧ Summable (tiltedMass γ (linearTilt v)) ∧
    h = tiltWeight γ (linearTilt v) o)

variable {γ N c₀ C₀ : ℝ} {o : Site} {h : Site → ℝ} {R : ℕ}

theorem paper_log (hN : 2 ≤ N) : 1 ≤ log (2+N) := by
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [log_inv] at hu
  have hv := log_le_log (by norm_num : (0:ℝ) < 2*2)
    (show (2:ℝ)*2 ≤ 2+N by linarith)
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)] at hv
  linarith

theorem PaperRule.admissible (t : PaperRule γ o N c₀ C₀ h)
    (hγ : 0 ≤ γ) (hN : 2 ≤ N) (hC : 0 ≤ C₀) (hr : R ≤ ⌈N⌉₊) :
    Admissible γ o R c₀ (8*C₀) h := by
  rcases t with ⟨y,hy,hp,rfl⟩ | he | ⟨v,hv,hs,rfl⟩
  · refine Or.inr (Or.inl ⟨y,hr.trans (Nat.ceil_le.mpr hy),?_,rfl⟩)
    have hu := paper_log (hN.trans hy)
    have hl := zero_lt_one.trans_le hu
    rw [zpow_neg,zpow_ofNat,rpow_neg hl.le,← div_eq_mul_inv,← div_eq_mul_inv,
      div_le_iff₀ (rpow_pos_of_pos hl _),div_le_iff₀ (by positivity)] at hp
    refine hp.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu (by linarith))
      (mul_nonneg (G_nonneg hγ _) (sq_nonneg _))
  · exact Or.inl he
  · refine Or.inr (Or.inr ⟨linearTilt v,hs,?_,rfl⟩)
    intro z
    have hr' : (R:ℝ) ≤ N*2 :=
      (Nat.cast_le.mpr hr).trans ((Nat.ceil_lt_add_one (by linarith : 0 ≤ N)).le.trans
        (by linarith))
    have hn : 0 ≤ 4 * euclidean v * maxRadius z := by unfold euclidean; positivity
    refine (mul_le_mul (linearTilt_bound v z) hr' (by positivity) hn).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (maxRadius z) (α := ℝ))]

end
end IsingLattice.Grid
