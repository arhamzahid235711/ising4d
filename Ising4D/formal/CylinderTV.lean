import Ising4D.formal.PaddedPair

/-!
# Joint total variation for finite count windows

A bounded test may depend jointly on the two colours. Both marginals
are finite source masses of total mass at most one. Telescoping the
two product measures therefore costs at most the sum of the two
single-current variations, without a division by the total mass.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

variable {β : ℝ} {H : Finset Edge} {S : Finset Site}

def variation (β : ℝ) (H : Finset Edge) (A : Bits Site) (S : Finset Site) : ℝ :=
  ∑' q, |finiteLaw β H A S q - law β H A q|

theorem single_variation (hβ : 0 ≤ β) (h : H ⊆ window S) (A : Bits Site)
    (f : Counts H → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    |finiteTest β H A f S - test β H A f| ≤ variation β H A S := by
  have ht := (finiteLaw_test hβ h A f hf).sub (law_test_summable hβ H A f hf).hasSum
  have hs := ((finiteLaw_summable hβ H A S).sub (law_summable hβ H A)).abs
  unfold test
  rw [← ht.tsum_eq,← Real.norm_eq_abs]
  have hw := summable_real_norm ht.summable
  refine (norm_tsum_le_tsum_norm hw).trans (hw.tsum_le_tsum (fun n => ?_) hs)
  rw [← sub_mul, Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf n)

theorem test_bound (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site)
    (f : Counts H → ℝ) {M : ℝ} (hf : ∀ n, |f n| ≤ M) : |test β H A f| ≤ M :=
  le_of_tendsto (finiteTest_tendsto hβ H A f hf).abs
    (Eventually.of_forall (finiteTest_bound hβ H A f hf))

theorem joint_variation (hβ : 0 ≤ β) (h : H ⊆ window S) (A B : Bits Site)
    (f : Counts H → Counts H → ℝ) (hf : ∀ n m, |f n m| ≤ 1) :
    |finitePair β H A B f S - pairTest β H A B f| ≤
      variation β H A S + variation β H B S := by
  let g := fun n => finiteTest β H B (f n) S
  let k := fun n => test β H B (f n)
  have hg (n) : |g n| ≤ 1 := finiteTest_bound hβ H B (f n) (hf n) S
  have hk (n) : |k n| ≤ 1 := test_bound hβ H B (f n) (hf n)
  have he : finitePair β H A B f S = finiteTest β H A g S := by
    rw [finitePair,pairW_iterated _ _ _ _ _ _ (fun _ _ => hf _ _)]
    simp only [finiteTest,g,observe_eq_tsum]
  rw [he]
  refine (abs_sub_le _ (test β H A g) _).trans
    (add_le_add (single_variation hβ h A g hg) ?_)
  have hs : test β H A g - test β H A k = test β H A (fun n => g n - k n) := by
    rw [test,test,test,← (law_test_summable hβ H A g hg).tsum_sub
      (law_test_summable hβ H A k hk)]
    exact tsum_congr fun _ => (mul_sub _ _ _).symm
  change |test β H A g - test β H A k| ≤ _
  rw [hs]
  exact test_bound hβ H A _ fun n => single_variation hβ h B (f n) (hf n)

theorem cylinder_tv (hβ : 0 ≤ β) (H : Finset Edge) (A B : Bits Site)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S in atTop, ∀ U : Set (Counts H × Counts H),
      |(padded β A B S).real (pairCylinder H U) -
        ((measure β A).prod (measure β B)).real (pairCylinder H U)| < ε := by
  have ht := (finiteLaw_tv hβ H A).add (finiteLaw_tv hβ H B)
  rw [add_zero] at ht
  filter_upwards [eventually_window H,ht.eventually_lt_const hε] with S hS hl
  intro U
  rw [padded_cylinder hβ,measure_pairCylinder_real hβ]
  exact (joint_variation hβ hS A B _ (fun n m => indicator_bound U (n,m))).trans_lt hl

end
end IsingLattice.Cylinder
