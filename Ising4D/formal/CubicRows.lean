import Ising4D.formal.PlaneMass

/-!
# Spatial pieces of the spin transform

The middle annulus uses its actual mass bound in two different ways.
For short scales one sums the infrared envelope. For an annulus near
the matching scale the smaller upper bound is the full susceptibility.
All three rows are restrictions of the free infinite-volume correlation.
-/

namespace IsingLattice.Spectral
noncomputable section
open Finset

def spectrum (f : Site → ℝ) (k : Frequency) := ∑' x, wave k x * f x

def annularRow (β : ℝ) (m n : ℕ) (x : Site) := truncRow β n x - truncRow β m x

def outerRow (β : ℝ) (n : ℕ) (x : Site) := G β x - truncRow β n x

structure RowBound (f : Site → ℝ) (A M : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  summable : Summable f
  mass : ∑' x, f x ≤ A
  bound : ∀ x, f x ≤ M

variable {β I A M : ℝ} {m n : ℕ} {f : Site → ℝ}

theorem RowBound.mass_nonneg (h : RowBound f A M) : 0 ≤ A :=
  (tsum_nonneg h.nonneg).trans h.mass

theorem RowBound.bound_nonneg (h : RowBound f A M) : 0 ≤ M := (h.nonneg 0).trans (h.bound 0)

theorem RowBound.series (h : RowBound f A M) (k : Frequency) :
    Summable (fun x => wave k x * f x) := by
  apply Summable.of_norm_bounded _ h.summable
  intro x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.nonneg x)]
  exact mul_le_of_le_one_left (h.nonneg x) (wave_bound k x)

theorem RowBound.transform (h : RowBound f A M) (k : Frequency) : |spectrum f k| ≤ A := by
  rw [←Real.norm_eq_abs,spectrum]
  have hs := IsingCurrent.summable_real_norm (h.series k)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum ?_ h.summable).trans h.mass)
  intro x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.nonneg x)]
  exact mul_le_of_le_one_left (h.nonneg x) (wave_bound k x)

theorem spin_row (hβ : 0 ≤ β) (hs : Summable (G β)) : RowBound (G β) (chi β) 1 :=
  ⟨G_nonneg hβ,hs,le_rfl,G_le_one hβ⟩

theorem trunc_nonneg (hβ : 0 ≤ β) (n : ℕ) (x : Site) : 0 ≤ truncRow β n x := by
  unfold truncRow
  split
  · exact G_nonneg hβ x
  · exact le_rfl

theorem trunc_le (hβ : 0 ≤ β) (n : ℕ) (x : Site) : truncRow β n x ≤ G β x := by
  unfold truncRow
  split
  · exact le_rfl
  · exact G_nonneg hβ x

theorem trunc_summable (β : ℝ) (n : ℕ) : Summable (truncRow β n) :=
  summable_of_ne_finset_zero (s := box n) (fun _ hx => if_neg hx)

theorem trunc_total (β : ℝ) (n : ℕ) :
    ∑' x, truncRow β n x = ∑ x ∈ box n, G β x := by
  rw [tsum_eq_sum (f := truncRow β n) (s := box n) (fun _ hx => if_neg hx)]
  exact sum_congr rfl fun _ hx => if_pos hx

theorem trunc_bound (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (n : ℕ) :
    RowBound (truncRow β n) (41*I*((n:ℝ)+1)^2) 1 := by
  refine ⟨trunc_nonneg hβ n,trunc_summable β n,?_,
    fun x => (trunc_le hβ n x).trans (G_le_one hβ x)⟩
  rw [trunc_total]
  refine (infrared_box hβ hir n).trans ?_
  rw [mul_comm 41,mul_assoc I 41]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    (zero_le_one.trans (hir.one_le hβ))

theorem annular_nonneg (hβ : 0 ≤ β) (hm : m ≤ n) (x : Site) :
    0 ≤ annularRow β m n x := by
  by_cases hx : x ∈ box m
  · simp [annularRow,truncRow,hx,box_mono hm hx]
  · rw [annularRow,show truncRow β m x = 0 from if_neg hx,sub_zero]
    exact trunc_nonneg hβ n x

theorem annular_le (hβ : 0 ≤ β) (m n : ℕ) (x : Site) : annularRow β m n x ≤ truncRow β n x :=
  sub_le_self _ (trunc_nonneg hβ m _)

theorem annular_summable (β : ℝ) (m n : ℕ) : Summable (annularRow β m n) :=
  (trunc_summable β n).sub (trunc_summable β m)

theorem outer_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I) (n : ℕ) :
    RowBound (outerRow β n) (chi β) (I / ((n:ℝ)+1)^2) := by
  have hh : Summable (outerRow β n) := hs.sub (trunc_summable β n)
  refine ⟨fun x => sub_nonneg.mpr (trunc_le hβ n x),hh,
    hh.tsum_le_tsum (fun x => sub_le_self _ (trunc_nonneg hβ n x)) hs,?_⟩
  intro x
  by_cases hx : x ∈ box n
  · have hi := zero_le_one.trans (hir.one_le hβ)
    rw [outerRow,truncRow,if_pos hx,sub_self]
    positivity
  · simpa only [outerRow,truncRow,if_neg hx,sub_zero] using outside_plus hβ hir hx

theorem annular_bound (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (hm : m ≤ n) :
    RowBound (annularRow β m n) (41*I*((n:ℝ)+1)^2) (I / ((m:ℝ)+1)^2) := by
  have hs := annular_summable β m n
  refine ⟨annular_nonneg hβ hm,hs,
    (hs.tsum_le_tsum (annular_le hβ m n) (trunc_summable β n)).trans
      (trunc_bound hβ hir n).mass,?_⟩
  intro x
  by_cases hx : x ∈ box m
  · have hi := zero_le_one.trans (hir.one_le hβ)
    rw [annularRow,truncRow,truncRow,if_pos hx,if_pos (box_mono hm hx),sub_self]
    positivity
  · exact (annular_le hβ m n x).trans ((trunc_le hβ n x).trans (outside_plus hβ hir hx))

theorem annular_chi (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hm : m ≤ n) : RowBound (annularRow β m n) (chi β) (I / ((m:ℝ)+1)^2) := by
  have ha := annular_bound hβ hir hm
  exact ⟨ha.nonneg,ha.summable,ha.summable.tsum_le_tsum
    (fun x => (annular_le hβ m n x).trans (trunc_le hβ n x)) hs,ha.bound⟩

theorem annular_transform (β : ℝ) (m n : ℕ) (k : Frequency) :
    spectrum (annularRow β m n) k =
      spectrum (truncRow β n) k - spectrum (truncRow β m) k := by
  simp only [spectrum,annularRow,mul_sub]
  exact (trunc_series β n (wave k)).tsum_sub (trunc_series β m (wave k))

theorem three_transforms (hβ : 0 ≤ β) (hs : Summable (G β)) (m n : ℕ) (k : Frequency) :
    spinTransform k β = spectrum (truncRow β m) k + spectrum (annularRow β m n) k +
      spectrum (outerRow β n) k := by
  rw [annular_transform]
  have ho : spectrum (outerRow β n) k = spinTransform k β - spectrum (truncRow β n) k := by
    simp only [spectrum,outerRow,mul_sub,spinTransform]
    exact (wave_summable hβ hs k).tsum_sub (trunc_series β n (wave k))
  rw [ho]
  ring

end
end IsingLattice.Spectral
