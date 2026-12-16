import Ising4D.formal.PalmStep

/-!
# Bounded tests on countably supported real probability masses

The state spaces below need no topology. This is used to pass joint
count tests from finite windows of currents to finite subsets of sites.
Each point of the limiting law eventually has its exact mass.
-/

namespace IsingLattice

open Finset Filter IsingCurrent
open scoped Classical Topology
noncomputable section

/-- Convenience wrapper for an actual nonnegative mass with sum one. -/
structure PalmWeights (α : Type*) where
  w : α → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : HasSum w 1

namespace PalmWeights

variable {α γ ι κ : Type*}

def avg (P : PalmWeights α) (f : α → ℝ) : ℝ := ∑' i, P.w i * f i

def prod (P : PalmWeights α) (Q : PalmWeights γ) : PalmWeights (α × γ) where
  w p := P.w p.1 * Q.w p.2
  nonneg p := mul_nonneg (P.nonneg p.1) (Q.nonneg p.2)
  total := by simpa only [one_mul] using hasSum_real_mul P.total Q.total

variable (P : PalmWeights α) (Q : PalmWeights γ) {f g : α → ℝ} {M N : ℝ}

theorem integrable (h : ∀ i, |f i| ≤ M) : Summable (fun i => P.w i * f i) := by
  refine Summable.of_norm_bounded _ (P.total.summable.mul_right M) fun i => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (P.nonneg i),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h i) (P.nonneg i)

theorem avg_const (a : ℝ) : P.avg (fun _ => a) = a := by
  rw [avg,tsum_mul_right,P.total.tsum_eq,one_mul]

theorem avg_mul (a : ℝ) (f : α → ℝ) : P.avg (fun i => a * f i) = a * P.avg f := by
  unfold avg
  simp_rw [← mul_assoc,mul_comm _ a, mul_assoc]
  rw [tsum_mul_left]

theorem avg_add (hf : ∀ i, |f i| ≤ M) (hg : ∀ i, |g i| ≤ N) :
    P.avg (fun i => f i + g i) = P.avg f + P.avg g := by
  simp only [avg,mul_add]
  exact (P.integrable hf).tsum_add (P.integrable hg)

theorem avg_sub (hf : ∀ i, |f i| ≤ M) (hg : ∀ i, |g i| ≤ N) :
    P.avg (fun i => f i - g i) = P.avg f - P.avg g := by
  simp only [avg,mul_sub]
  exact (P.integrable hf).tsum_sub (P.integrable hg)

theorem avg_le (hf : ∀ i, |f i| ≤ M) (hg : ∀ i, |g i| ≤ N) (h : ∀ i, f i ≤ g i) :
    P.avg f ≤ P.avg g :=
  (P.integrable hf).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
    (h i) (P.nonneg i)) (P.integrable hg)

theorem avg_abs (hf : ∀ i, |f i| ≤ M) : |P.avg f| ≤ M := by
  rw [abs_le]
  constructor
  · simpa only [avg_const] using
      P.avg_le (fun _ => le_rfl : ∀ _ : α, |(-M)| ≤ |(-M)|) hf (fun i => (abs_le.mp (hf i)).1)
  · simpa only [avg_const] using
      P.avg_le hf (fun _ => le_rfl : ∀ _ : α, |M| ≤ |M|) (fun i => (abs_le.mp (hf i)).2)

theorem avg_diff (hf : ∀ i, |f i| ≤ M) (hg : ∀ i, |g i| ≤ N)
    {δ : ℝ} (h : ∀ i, |f i - g i| ≤ δ) : |P.avg f - P.avg g| ≤ δ := by
  rw [← P.avg_sub hf hg]
  exact P.avg_abs h

theorem avg_prod {F : α × γ → ℝ} (h : ∀ p, |F p| ≤ M) :
    (P.prod Q).avg F = P.avg (fun i => Q.avg (fun j => F (i,j))) := by
  unfold avg
  rw [((P.prod Q).integrable h).tsum_prod]
  refine tsum_congr fun i => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun j => mul_assoc _ _ _

theorem avg_comm {F : α → γ → ℝ} (h : ∀ i j, |F i j| ≤ M) :
    P.avg (fun i => Q.avg (F i)) = Q.avg (fun j => P.avg (fun i => F i j)) := by
  rw [← avg_prod P Q (F := fun p => F p.1 p.2) (fun p => h _ _)]
  rw [← avg_prod Q P (F := fun p => F p.2 p.1) (fun p => h _ _)]
  unfold avg
  rw [← (Equiv.prodComm α γ).tsum_eq (fun p => (Q.prod P).w p * F p.2 p.1)]
  exact tsum_congr fun p => by simp only [prod, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    mul_comm (P.w p.1) (Q.w p.2)]

theorem avg_prod_sep (f : α → ℝ) (g : γ → ℝ)
    (hf : ∀ i, |f i| ≤ M) (hg : ∀ j, |g j| ≤ N) :
    (P.prod Q).avg (fun p => f p.1 * g p.2) = P.avg f * Q.avg g := by
  unfold avg
  rw [← (hasSum_real_mul (P.integrable hf).hasSum (Q.integrable hg).hasSum).tsum_eq]
  exact tsum_congr fun _ => mul_mul_mul_comm _ _ _ _

def point (X : α → ι) (x : ι) : ℝ := P.avg (fun i => if X i = x then 1 else 0)

theorem indicator_bound (X : α → ι) (x : ι) (i : α) :
    |if X i = x then (1:ℝ) else 0| ≤ 1 := by
  split <;> simp

theorem point_prod (X : α → ι) (Y : γ → κ) (x : ι) (y : κ) :
    (P.prod Q).point (fun p => (X p.1,Y p.2)) (x,y) = P.point X x * Q.point Y y := by
  rw [point,point,point, ← avg_prod_sep P Q _ _ (indicator_bound X x) (indicator_bound Y y)]
  congr 1
  funext p
  by_cases hx : X p.1 = x <;> by_cases hy : Y p.2 = y <;> simp [hx,hy]

theorem sum_point_le (X : α → ι) (F : ι → ℝ) (hF : ∀ x, |F x| ≤ M)
    (hp : ∀ x, 0 ≤ F x) (T : Finset ι) :
    ∑ x ∈ T, P.point X x * F x ≤ P.avg (fun i => F (X i)) := by
  let term (x : ι) (i : α) := P.w i * (if X i = x then (1:ℝ) else 0) * F x
  have hs : ∀ x ∈ T, Summable (term x) := fun x _ =>
    (P.integrable (indicator_bound X x)).mul_right (F x)
  have he (x : ι) : P.point X x * F x = ∑' i, term x i := tsum_mul_right.symm
  simp_rw [he]
  rw [← Summable.tsum_finsetSum hs]
  refine (summable_sum hs).tsum_le_tsum ?_ (P.integrable fun i => hF (X i))
  intro i
  by_cases hx : X i ∈ T
  · rw [sum_eq_single_of_mem (X i) hx]
    · simp [term]
    · exact fun x _ hn => by simp [term, Ne.symm hn]
  · rw [sum_eq_zero fun x hx' => by
      have hn : X i ≠ x := fun e => hx (e.symm ▸ hx')
      simp [term,hn]]
    exact mul_nonneg (P.nonneg _) (hp _)

variable {I : Type*} {l : Filter I} {A : I → Type*} (W : ∀ i, PalmWeights (A i))
  (X : ∀ i, A i → γ) (R : PalmWeights γ)

theorem eventually_lower (he : ∀ x, ∀ᶠ i in l, (W i).point (X i) x = R.w x)
    (F : γ → ℝ) (hF : ∀ x, |F x| ≤ M) (hp : ∀ x, 0 ≤ F x)
    {a : ℝ} (ha : a < R.avg F) :
    ∀ᶠ i in l, a < (W i).avg (fun z => F (X i z)) := by
  have ht : Tendsto (fun T : Finset γ => ∑ x ∈ T, R.w x * F x) atTop (𝓝 (R.avg F)) :=
    (R.integrable hF).hasSum
  obtain ⟨T,hT⟩ := (ht.eventually (eventually_gt_nhds ha)).exists
  have hh : ∀ᶠ i in l, ∀ x ∈ T, (W i).point (X i) x = R.w x :=
    (eventually_all_finset T).mpr fun x _ => he x
  filter_upwards [hh] with i hi
  apply lt_of_lt_of_le _ ((W i).sum_point_le (X i) F hF hp T)
  rwa [sum_congr rfl (show ∀ x ∈ T,
    (W i).point (X i) x * F x = R.w x * F x from fun x hx => by rw [hi x hx])]

/-- Passage to the limit for all bounded signed tests, with the
underlying count spaces allowed to vary with the observation window. -/
theorem avg_tendsto (he : ∀ x, ∀ᶠ i in l, (W i).point (X i) x = R.w x)
    (F : γ → ℝ) (hF : ∀ x, |F x| ≤ 1) :
    Tendsto (fun i => (W i).avg (fun z => F (X i z))) l (𝓝 (R.avg F)) := by
  have h1 : ∀ _ : γ, |(1:ℝ)| ≤ 1 := fun _ => le_of_eq abs_one
  have h2 (i : I) : ∀ _ : A i, |(1:ℝ)| ≤ 1 := fun _ => le_of_eq abs_one
  rw [tendsto_order]
  constructor
  · intro a ha
    have hu (x : γ) : |1 + F x| ≤ 2 := by
      have ht := abs_add (1:ℝ) (F x)
      rw [abs_one] at ht
      linarith [hF x]
    have hp (x : γ) : 0 ≤ 1 + F x := by linarith [(abs_le.mp (hF x)).1]
    have hl : 1 + a < R.avg (fun x => 1 + F x) := by
      rw [avg_add _ h1 hF,avg_const]
      exact add_lt_add_of_le_of_lt le_rfl ha
    filter_upwards [eventually_lower W X R he _ hu hp hl] with i hi
    rwa [avg_add (W i) (h2 i) (fun z => hF (X i z)),avg_const,add_lt_add_iff_left] at hi
  · intro a ha
    have hu (x : γ) : |1 - F x| ≤ 2 := by
      have ht := abs_sub (1:ℝ) (F x)
      rw [abs_one] at ht
      linarith [hF x]
    have hp (x : γ) : 0 ≤ 1 - F x := by linarith [(abs_le.mp (hF x)).2]
    have hl : 1 - a < R.avg (fun x => 1 - F x) := by
      rw [avg_sub _ h1 hF,avg_const]
      exact sub_lt_sub_left ha _
    filter_upwards [eventually_lower W X R he _ hu hp hl] with i hi
    rwa [avg_sub (W i) (h2 i) (fun z => hF (X i z)),avg_const,sub_lt_sub_iff_left] at hi

end PalmWeights

end
end IsingLattice
