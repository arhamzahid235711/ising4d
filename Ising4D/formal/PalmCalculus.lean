import Ising4D.formal.PalmStep
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differentiating the observed Palm transform

The component state space is infinite, but a fixed finite observation
has only finitely many possible counts. Derivatives therefore reduce
to a finite sum. We use an explicit primitive and the mean value
theorem to integrate the one-step error estimates.
-/

namespace IsingLattice.PalmEstimate

open IsingCurrent Finset Filter
open scoped Classical Topology
noncomputable section

variable {β a s : ℝ} {A : Finset Site}

def countMass (β : ℝ) (A : Finset Site) (k : ℕ) : ℝ :=
  mean β (fun P => if (A ∩ commonSites P).card = k then 1 else 0)

/-- No integrability premise is required for f. Only values at the
integers from zero through the size of A occur. -/
theorem mean_count (hβ : 0 ≤ β) (hG : Summable (G β)) (A : Finset Site) (f : ℝ → ℝ) :
    mean β (fun P => f (commonCount A P)) =
      ∑ k ∈ range (A.card+1), countMass β A k * f k := by
  let a (k : ℕ) (P : PalmPair) : ℝ := if (A ∩ commonSites P).card = k then 1 else 0
  let g (k : ℕ) (P : PalmPair) := commonLaw β 0 P * a k P * f k
  have hs (k : ℕ) (_ : k ∈ range (A.card+1)) : Summable (g k) := by
    have hi : Integrable β (a k) :=
      integrable_unit hβ hG _ fun P => by unfold a; split <;> simp
    exact hi.hasSum.summable.mul_right _
  have he (k : ℕ) : countMass β A k * f k = ∑' P, g k P := tsum_mul_right.symm
  simp_rw [he]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun P => ?_
  have hk : (A ∩ commonSites P).card ∈ range (A.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_left))
  rw [sum_eq_single_of_mem _ hk]
  · simp [g,a,commonCount_card]
  · exact fun k _ hn => by simp [g,a,Ne.symm hn]

theorem mean_count_deriv (hβ : 0 ≤ β) (hG : Summable (G β)) (A : Finset Site)
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (s : ℝ)
    (hf : ∀ x, 0 ≤ x → HasDerivAt (fun u => f u x) (g x) s) :
    HasDerivAt (fun u => mean β (fun P => f u (commonCount A P)))
      (mean β (fun P => g (commonCount A P))) s := by
  simp_rw [mean_count hβ hG]
  exact HasDerivAt.sum fun k _ => (hf k (Nat.cast_nonneg k)).const_mul _

def kernel (a s x : ℝ) : ℝ :=
  if x = 0 then s else (a/x) * (1 - palmExp (s/a) x)

/-- An explicit primitive in the Laplace parameter. -/
def primitive (β : ℝ) (A : Finset Site) (a s : ℝ) : ℝ :=
  mean β (fun P => kernel a s (commonCount A P))

theorem palmExp_deriv (a x s : ℝ) :
    HasDerivAt (fun u => palmExp (u/a) x) ((-1/a) * (x * palmExp (s/a) x)) s := by
  unfold palmExp
  convert (((hasDerivAt_id s).div_const a).mul_const x).neg.exp using 1
  dsimp only [id]
  ring

theorem kernel_deriv (ha : 0 < a) (x s : ℝ) :
    HasDerivAt (fun u => kernel a u x) (palmExp (s/a) x) s := by
  by_cases hx : x = 0
  · simp only [kernel,hx,ite_true,palmExp,mul_zero,neg_zero,Real.exp_zero]
    exact hasDerivAt_id s
  simp only [kernel,if_neg hx]
  convert ((palmExp_deriv a x s).const_sub 1).const_mul (a/x) using 1
  field_simp
  ring

theorem primitive_deriv (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (A : Finset Site) (s : ℝ) :
    HasDerivAt (primitive β A a) (transform β A (s/a)) s :=
  mean_count_deriv hβ hG A (kernel a) (palmExp (s/a)) s (fun x _ => kernel_deriv ha x s)

theorem transform_deriv (hβ : 0 ≤ β) (hG : Summable (G β)) (A : Finset Site) (a s : ℝ) :
    HasDerivAt (fun u => transform β A (u/a))
      (-(mean β (fun P => commonCount A P * expTest A (s/a) P) / a)) s := by
  have ht := mean_count_deriv hβ hG A (fun u x => palmExp (u/a) x)
    (fun x => (-1/a) * (x * palmExp (s/a) x)) s (fun x _ => palmExp_deriv a x s)
  rw [mean_const_mul] at ht
  unfold transform expTest
  convert ht using 1
  ring

theorem primitive_zero (β a : ℝ) (A : Finset Site) : primitive β A a 0 = 0 := by
  have he (x : ℝ) : kernel a 0 x = 0 := by simp [kernel,palmExp]
  simp only [primitive,mean,he,mul_zero,tsum_zero]

theorem transform_zero (hβ : 0 ≤ β) (hG : Summable (G β)) (A : Finset Site) :
    transform β A 0 = 1 := by
  simp [transform,mean,expTest,palmExp,(commonLaw_mass hβ hG 0).tsum_eq]

theorem primitive_bounds (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hs : 0 ≤ s) (A : Finset Site) : 0 ≤ primitive β A a s ∧ primitive β A a s ≤ s := by
  have hb (x : ℝ) (hx : 0 ≤ x) : 0 ≤ kernel a s x ∧ kernel a s x ≤ s := by
    unfold kernel
    split
    · exact ⟨hs,le_rfl⟩
    · rename_i hh
      have hp := lt_of_le_of_ne hx (Ne.symm hh)
      have hu := (palmExp_bounds (div_nonneg hs ha.le) hx).2
      refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hu), ?_⟩
      refine le_trans (mul_le_mul_of_nonneg_left one_sub_palmExp
        (div_nonneg ha.le hx)) (le_of_eq ?_)
      field_simp
      ring
  have hl := fun P => hb _ (commonCount_nonneg A P)
  have hi : Integrable β (fun P => kernel a s (commonCount A P)) :=
    integrable_bounded hβ hG _ fun P => (abs_of_nonneg (hl P).1).trans_le (hl P).2
  refine ⟨tsum_nonneg fun P => mul_nonneg (commonLaw_nonneg hβ 0 P) (hl P).1, ?_⟩
  have ht := (commonLaw_mass hβ hG 0).mul_right s
  rw [one_mul] at ht
  exact hasSum_le (fun P => mul_le_mul_of_nonneg_left (hl P).2 (commonLaw_nonneg hβ 0 P))
    hi.hasSum ht

/-- A uniform derivative error controls the primitive, including s=0. -/
theorem integrate_error {F G : ℝ → ℝ} {M : ℝ} (hs : 0 ≤ s)
    (h0 : F 0 = 0) (hd : ∀ u, HasDerivAt F (G u) u)
    (he : ∀ u, 0 ≤ u → u ≤ s → |G u| ≤ M) : |F s| ≤ M*s := by
  have ht := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (fun u _ => (hd u).hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact he u hu.1 hu.2.le) s ⟨hs,le_rfl⟩
  simpa only [Real.norm_eq_abs,h0,sub_zero] using ht

end
end IsingLattice.PalmEstimate
