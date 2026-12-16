import Ising4D.formal.Partition
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Observing one finite current away from arbitrary coupling reductions

The paper's `eq:sgdom` compares current masses, each divided by its own
sourceless partition function. We keep the full source string, without
dividing by a source correlation. A deleted designated site, as distinct
from merely setting bond strengths to zero, is masked separately.

For complete deletion we retain an exact event of the two-current total.
For partial reductions the binomial formula splits off the decrement
current. Switching its boundary on the unobserved bonds proves the
comparison term by term. No restriction is placed on the number of bonds
that change or on their remaining strengths, which may be zero.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset

variable {E V : Type*}

/-- The test reads the counts only on the indicated bonds. -/
def Observes (I : E → Prop) (F : Counts E → ℝ) : Prop :=
  ∀ n m, (∀ e, I e → n e = m e) → F n = F m

variable [Fintype E] [DecidableEq V]

def observedRaw (G : Bonds E V) (J : E → ℝ) (A : Bits V)
    (F : Counts E → ℝ) : ℝ :=
  ∑' n, mass G J A n * F n

/-- Integral of a signed test against the manuscript's single-current mass. -/
def observe (G : Bonds E V) (J : E → ℝ) (A : Bits V)
    (F : Counts E → ℝ) : ℝ :=
  observedRaw G J A F / Z G J 0

section Single

variable (G : Bonds E V) (J : E → ℝ) (A : Bits V)

theorem summable_observedRaw (F : Counts E → ℝ) {M : ℝ} (hF : ∀ n, |F n| ≤ M) :
    Summable fun n => mass G J A n * F n := by
  apply Summable.of_norm_bounded _ ((summable_real_norm (summable_mass G J A)).mul_right M)
  intro n
  rw [norm_mul, Real.norm_eq_abs (F n)]
  exact mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)

theorem observe_eq_tsum (F : Counts E → ℝ) :
    observe G J A F = ∑' n, W G J A n * F n := by
  unfold observe observedRaw W
  rw [← tsum_div_const]
  exact tsum_congr fun n => (div_mul_eq_mul_div _ _ _).symm

theorem observedRaw_one : observedRaw G J A (fun _ => 1) = Z G J A := by
  simp [observedRaw, Z]

theorem observe_one : observe G J A (fun _ => 1) = correlation G J A := by
  rw [observe, observedRaw_one, correlation]

theorem observe_nonneg (hJ : ∀ e, 0 ≤ J e) {F : Counts E → ℝ}
    (hF : ∀ n, 0 ≤ F n) : 0 ≤ observe G J A F := by
  rw [observe_eq_tsum]
  exact tsum_nonneg fun n => mul_nonneg (W_nonneg G J A hJ n) (hF _)

theorem observe_add (F H : Counts E → ℝ) {M N : ℝ}
    (hF : ∀ n, |F n| ≤ M) (hH : ∀ n, |H n| ≤ N) :
    observe G J A (fun n => F n + H n) = observe G J A F + observe G J A H := by
  unfold observe observedRaw
  rw [← add_div, ← (summable_observedRaw G J A F hF).tsum_add
      (summable_observedRaw G J A H hH)]
  simp only [mul_add]

theorem observe_neg (F : Counts E → ℝ) :
    observe G J A (fun n => -F n) = -observe G J A F := by
  simp [observe, observedRaw, tsum_neg, neg_div]

theorem observedRaw_mul_Z (K : E → ℝ) (B : Bits V) (F : Counts E → ℝ)
    {M : ℝ} (hF : ∀ n, |F n| ≤ M) :
    observedRaw G J A F * Z G K B = pairRaw G J K A B (fun n _ => F n) := by
  have h := tsum_mul_tsum_of_summable_norm
    (summable_real_norm (summable_observedRaw G J A F hF))
    (summable_real_norm (summable_mass G K B))
  refine h.trans (tsum_congr fun p => ?_)
  simp only [pairTerm]
  ac_rfl

end Single

/-- The ratio here is the reciprocal of the multiplier in eq:sgdom.
`J` is the full system, `K` the reduced one, and `I` the test support. -/
def partition_ratio (G : Bonds E V) (J K : E → ℝ) (I : E → Prop) : ℝ :=
  Z G K 0 * Z G (eraseBonds I J) 0 / (Z G J 0 * Z G (eraseBonds I K) 0)

theorem partition_ratio_pos (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) :
    0 < partition_ratio G J K I :=
  div_pos (mul_pos (Z_pos G K hK) (Z_pos G _ (eraseBonds_nonneg I J hJ)))
    (mul_pos (Z_pos G J hJ) (Z_pos G _ (eraseBonds_nonneg I K hK)))

theorem partition_ratio_mul_observe (G : Bonds E V) (J K : E → ℝ)
    (I : E → Prop) (A : Bits V) (F : Counts E → ℝ) (hK : ∀ e, 0 ≤ K e) :
    partition_ratio G J K I * observe G K A F =
      observedRaw G K A F * Z G (eraseBonds I J) 0 /
        (Z G J 0 * Z G (eraseBonds I K) 0) := by
  unfold partition_ratio observe
  rw [div_mul_eq_mul_div, mul_comm (Z G K 0), mul_assoc,
    mul_div_cancel₀ _ (Z_pos G K hK).ne', mul_comm]

/-- The exact identity (1) of notes/geometry-stress.md for a full deletion.
The switched measure on the right keeps the event of a feasible toggle. -/
theorem sgdom_deletion_exact (G : Bonds E V) (J : E → ℝ) (I O : E → Prop)
    (A : Bits V) (F : Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hIO : ∀ e, I e → ¬O e) (hF : Observes I F)
    {M : ℝ} (hBound : ∀ n, |F n| ≤ M) :
    partition_ratio G J (eraseBonds O J) I * observe G (eraseBonds O J) A F =
      pairW G J (eraseBonds I (eraseBonds O J)) A 0
        (onTotal (Movable G I O 0) (fun n _ => F n)) := by
  let K := eraseBonds I (eraseBonds O J)
  have hK (e : E) (hi : ¬I e) (ho : ¬O e) : J e = K e := by
    simp [K, eraseBonds, replaceOn, hi, ho]
  have h := weighted_switch G J K I O A 0 0 (Movable G I O 0)
    (fun _ n _ => F n) hK (fun _ n _ m _ hn _ => hF n m hn)
    (fun _ n _ => hBound n) (fun _ hp => hp)
  have h1 : replaceOn O J K = eraseBonds O J := by
    funext e
    by_cases he : O e <;> simp [K, eraseBonds, replaceOn, he]
  have h2 : replaceOn O K J = eraseBonds I J := by
    funext e
    by_cases he : O e
    · have hi : ¬I e := fun hi => hIO e hi he
      simp [K, eraseBonds, replaceOn, he, hi]
    · simp [K, eraseBonds, replaceOn, he]
  rw [h1, h2, add_zero, zero_add] at h
  rw [partition_ratio_mul_observe _ _ _ _ _ _ (eraseBonds_nonneg _ _ hJ),
      observedRaw_mul_Z _ _ _ _ _ _ hBound, pairW, h]
  congr 1
  unfold pairRaw
  refine tsum_congr fun ⟨n,m⟩ => ?_
  by_cases hn : mass G (eraseBonds O J) A n = 0
  · simp [pairTerm, hn]
  by_cases hm : mass G (eraseBonds I J) 0 m = 0
  · simp [pairTerm, hm]
  simp only [pairTerm, onTotal, if_pos (deletion_movable _ _ _ _ A _ _ hn hm)]

/-- A second current on unobserved bonds switches its entire boundary.
The test on the first current is unchanged. -/
theorem observedRaw_switch (G : Bonds E V) (J : E → ℝ) (I : E → Prop)
    (A B : Bits V) (F : Counts E → ℝ) (hF : Observes I F)
    {M : ℝ} (hBound : ∀ n, |F n| ≤ M) :
    observedRaw G J A F * Z G (eraseBonds I J) B =
      pairRaw G J (eraseBonds I J) (A+B) 0 (onTotal
        (Movable G I (fun _ => False) B) (fun n _ => F n)) := by
  let K := eraseBonds I J
  let P := Movable G I (fun _ => False) B
  have sw := weighted_switch G J K I (fun _ => False) A B B P
    (fun _ n _ => F n) (fun e he _ => by simp [K, eraseBonds, replaceOn, he])
    (fun _ n _ m _ hn _ => hF n m hn) (fun _ n _ => hBound n) (fun _ hp => hp)
  have hB : B + B = 0 := by simpa using CurrentSwitch.add_cancel 0 B
  rw [replace_none, replace_none, hB] at sw
  rw [observedRaw_mul_Z _ _ _ _ _ _ hBound]
  refine Eq.trans ?_ sw
  unfold pairRaw
  refine tsum_congr fun ⟨n,m⟩ => ?_
  by_cases hm : mass G K B m = 0
  · dsimp only [K] at hm
    simp [pairTerm, hm, K]
  obtain ⟨hb,hs⟩ := mass_supported _ _ _ _ hm
  have hp : P (n+m) := (movable_iff_counts _ _ _ _ _).mpr
    ⟨m, le_add_self, hb, fun e he => hs e (by simp [K, eraseBonds, replaceOn, he]),
      fun _ h => h.elim⟩
  simp only [pairTerm, onTotal, if_pos hp, K]

theorem observedRaw_product_le (G : Bonds E V) (J : E → ℝ) (I : E → Prop)
    (A B : Bits V) (F : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hF : Observes I F)
    (hPos : ∀ n, 0 ≤ F n) {M : ℝ} (hBound : ∀ n, |F n| ≤ M) :
    observedRaw G J A F * Z G (eraseBonds I J) B ≤
      observedRaw G J (A+B) F * Z G (eraseBonds I J) 0 := by
  rw [observedRaw_switch G J I A B F hF hBound,
      observedRaw_mul_Z _ _ _ _ _ _ hBound]
  apply pairRaw_mono G J _ _ _ hJ (eraseBonds_nonneg _ _ hJ)
    (onTotal_bound _ (fun n _ => hBound n)) (fun n _ => hBound n)
  intro n m _ _
  unfold onTotal
  split
  · exact le_rfl
  · exact hPos _

section Convolution

/-- Splitting each total into the decrement count and the retained count. -/
theorem weight_convolution [DecidableEq E] (L K : E → ℝ) (N : Counts E) :
    weight (L+K) N = ∑ n ∈ splits N, weight L n * weight K (N-n) := by
  let f := fun (e : E) (i : ℕ) =>
    L e ^ i / (i.factorial : ℝ) * (K e ^ (N e - i) / ((N e - i).factorial : ℝ))
  calc
    _ = ∏ e, ∑ i ∈ range (N e + 1), f e i := by
      apply prod_congr rfl
      intro e _
      rw [Pi.add_apply, add_pow, div_eq_mul_inv, Finset.sum_mul]
      apply sum_congr rfl
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [← div_eq_mul_inv, mul_comm _ ((N e).choose i : ℝ), mul_div_assoc]
      exact choose_factor _ _ hi'
    _ = ∑ n ∈ splits N, ∏ e, f e (n e) :=
      prod_univ_sum (fun e => range (N e + 1)) f
    _ = _ := by
      refine sum_congr rfl fun n _ => ?_
      simp only [f, weight, prod_mul_distrib, Pi.sub_apply]

/-- A zero strength forces zero count on each positive-weight term. -/
theorem weight_supported (L : E → ℝ) (n : Counts E) (hn : weight L n ≠ 0)
    (e : E) (h : L e = 0) : n e = 0 := by
  by_contra hne
  apply hn
  exact prod_eq_zero (mem_univ e) (by simp [h, hne])

/-- The decrement current is unrestricted. Its boundary is added to the
source mask of the retained current. No decrement bond is observed. -/
theorem observedRaw_convolution (G : Bonds E V) (L K : E → ℝ) (I : E → Prop)
    (A : Bits V) (F : Counts E → ℝ) (hL : ∀ e, I e → L e = 0) (hF : Observes I F)
    {M : ℝ} (hBound : ∀ n, |F n| ≤ M) :
    HasSum (fun n => weight L n * observedRaw G K (A + G.boundary n) F)
      (observedRaw G (L+K) A F) := by
  classical
  let f := fun p : Counts E × Counts E =>
    weight L p.1 * (mass G K (A + G.boundary p.1) p.2 * F p.2)
  have hs : Summable f := by
    have hb := summable_mul_of_summable_norm
      (summable_real_norm (hasSum_weight L).summable)
      (summable_real_norm (hasSum_weight K).summable)
    apply Summable.of_norm_bounded _ ((summable_real_norm hb).mul_right M)
    intro p
    by_cases ha : G.boundary p.2 = A + G.boundary p.1
    · simp only [f, mass, if_pos ha, ← mul_assoc, norm_mul _ (F p.2),
        Real.norm_eq_abs (F p.2)]
      exact mul_le_mul_of_nonneg_left (hBound _) (norm_nonneg _)
    · have hM : 0 ≤ M := (abs_nonneg _).trans (hBound 0)
      simp only [f, mass, if_neg ha, zero_mul, mul_zero, norm_zero]
      exact mul_nonneg (norm_nonneg _) hM
  have hsplit (N : Counts E) (n : Counts E) (hn : n ∈ splits N) :
      f (n,N-n) = weight L n * weight K (N-n) *
        (if G.boundary N = A then F N else 0) := by
    by_cases h : weight L n = 0
    · simp [f, h]
    have hFN : F (N-n) = F N := by
      apply hF
      intro e he
      simp [weight_supported L n h e (hL e he)]
    have hc : G.boundary (N-n) + G.boundary n = G.boundary N := by
      have he : N - n + n = N := funext fun e =>
        Nat.sub_add_cancel (((mem_splits _ _).mp hn) e)
      rw [← Bonds.boundary_add, he]
    have hb : G.boundary (N-n) = A + G.boundary n ↔ G.boundary N = A := by
      constructor
      · intro he
        rw [← hc, he, CurrentSwitch.add_cancel]
      · intro he
        rw [← he, ← hc, CurrentSwitch.add_cancel]
    by_cases ha : G.boundary N = A <;> simp [f, mass, hb, ha, hFN, mul_assoc]
  have ht : HasSum f (observedRaw G (L+K) A F) := by
    rw [hs.hasSum_iff, tsum_by_total _ hs, observedRaw]
    refine tsum_congr fun N => ?_
    rw [sum_congr rfl (hsplit N), ← sum_mul, ← weight_convolution]
    by_cases h : G.boundary N = A <;> simp [mass, h]
  refine ht.prod_fiberwise fun n => ?_
  exact (summable_observedRaw G K (A + G.boundary n) F hBound).hasSum.mul_left (weight L n)

theorem Z_convolution (G : Bonds E V) (L K : E → ℝ) :
    HasSum (fun n => weight L n * Z G K (G.boundary n)) (Z G (L+K) 0) := by
  have h := observedRaw_convolution G L K (fun _ => False) 0 (fun _ => 1)
    (fun _ h => h.elim) (fun _ _ _ => rfl) (fun _ => le_of_eq abs_one)
  simpa only [observedRaw_one, zero_add] using h

end Convolution

/-- Raw projected inequality for an arbitrary reduction on the unobserved
bonds. The proof integrates the tested switch over the decrement current. -/
theorem sgdom_raw (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (A : Bits V) (F : Counts E → ℝ) (hK : ∀ e, 0 ≤ K e) (hKJ : K ≤ J)
    (hI : ∀ e, I e → K e = J e) (hF : Observes I F)
    (hPos : ∀ n, 0 ≤ F n) {M : ℝ} (hBound : ∀ n, |F n| ≤ M) :
    observedRaw G K A F * Z G (eraseBonds I J) 0 ≤
      observedRaw G J A F * Z G (eraseBonds I K) 0 := by
  let L := J - K
  have hL (e : E) (he : I e) : L e = 0 := by simp [L, hI _ he]
  have hE : L + eraseBonds I K = eraseBonds I J := by
    funext e
    by_cases he : I e
    · simp [eraseBonds, replaceOn, he, hL e he]
    · simp [L, eraseBonds, replaceOn, he]
  have hz := Z_convolution G L (eraseBonds I K)
  rw [hE] at hz
  have hw := observedRaw_convolution G L K I A F hL hF hBound
  rw [show L + K = J from sub_add_cancel J K] at hw
  refine hasSum_le ?_ (hz.mul_left (observedRaw G K A F)) (hw.mul_right (Z G (eraseBonds I K) 0))
  intro n
  have h := observedRaw_product_le G K I A (G.boundary n) F hK hF hPos hBound
  rw [mul_left_comm, mul_assoc (weight L n)]
  exact mul_le_mul_of_nonneg_left h (weight_nonneg _ (fun e => sub_nonneg.mpr (hKJ e)) _)

/-- The finite eq:sgdom, multiplied through by the strictly positive
partition ratio. The right hand side is in full-graph normalisation. -/
theorem sgdom (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (A : Bits V) (F : Counts E → ℝ) (hK : ∀ e, 0 ≤ K e) (hKJ : K ≤ J)
    (hI : ∀ e, I e → K e = J e) (hF : Observes I F)
    (hPos : ∀ n, 0 ≤ F n) {M : ℝ} (hBound : ∀ n, |F n| ≤ M) :
    partition_ratio G J K I * observe G K A F ≤ observe G J A F := by
  have hJ (e : E) := (hK e).trans (hKJ e)
  have hZ := Z_pos G _ (eraseBonds_nonneg I K hK)
  rw [partition_ratio_mul_observe _ _ _ _ _ _ hK]
  refine (div_le_div_of_nonneg_right
    (sgdom_raw G J K I A F hK hKJ hI hF hPos hBound)
    (mul_pos (Z_pos G J hJ) hZ).le).trans_eq ?_
  exact mul_div_mul_right _ _ hZ.ne'

theorem partition_ratio_le_one (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (hK : ∀ e, 0 ≤ K e) (hKJ : K ≤ J) (hI : ∀ e, I e → K e = J e) :
    partition_ratio G J K I ≤ 1 := by
  have hJ (e : E) := (hK e).trans (hKJ e)
  have h := sgdom G J K I 0 (fun _ => 1) hK hKJ hI
    (fun _ _ _ => rfl) (fun _ => zero_le_one) (fun _ => le_of_eq abs_one)
  simpa only [observe_one, correlation, div_self (Z_pos G K hK).ne',
    div_self (Z_pos G J hJ).ne', mul_one] using h

/-- No observation means arbitrary nonnegative increases in strengths
increase every source correlation, even on disconnected graphs. -/
theorem correlation_mono_strengths (G : Bonds E V) (J K : E → ℝ) (A : Bits V)
    (hK : ∀ e, 0 ≤ K e) (hKJ : K ≤ J) :
    correlation G K A ≤ correlation G J A := by
  have hJ (e : E) := (hK e).trans (hKJ e)
  have h := sgdom G J K (fun _ => False) A (fun _ => 1) hK hKJ (fun _ h => h.elim)
    (fun _ _ _ => rfl) (fun _ => zero_le_one) (fun _ => le_of_eq abs_one)
  have hz := mul_pos (Z_pos G J hJ) (Z_pos G K hK)
  simpa only [partition_ratio, eraseBonds, replace_none, mul_comm (Z G K 0) (Z G J 0),
    div_self hz.ne', one_mul, observe_one] using h

/-- The variation comparison (2) in notes/geometry-stress.md. This bounds
every signed test. Neither source partition function has to be positive. -/
theorem sgdom_tv (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (A : Bits V) (F : Counts E → ℝ) (hK : ∀ e, 0 ≤ K e) (hKJ : K ≤ J)
    (hI : ∀ e, I e → K e = J e) (hF : Observes I F) (hBound : ∀ n, |F n| ≤ 1) :
    |observe G J A F - observe G K A F| ≤
      correlation G J A - correlation G K A +
        2 * (1 - partition_ratio G J K I) * correlation G K A := by
  have h1 (n : Counts E) : |(1 : ℝ)| ≤ 1 := le_of_eq abs_one
  have hn (n : Counts E) : |-F n| ≤ 1 := by rw [abs_neg]; exact hBound n
  have hp (n : Counts E) : 0 ≤ 1 + F n := by
    linarith only [(abs_le.mp (hBound n)).1]
  have hm (n : Counts E) : 0 ≤ 1 + -F n := by
    linarith only [(abs_le.mp (hBound n)).2]
  have p := sgdom G J K I A (fun n => 1 + F n) hK hKJ hI
    (fun n m h => congrArg (fun x => 1 + x) (hF n m h)) hp
    (fun n => (abs_add_le _ _).trans (add_le_add (h1 n) (hBound n)))
  have m := sgdom G J K I A (fun n => 1 + -F n) hK hKJ hI
    (fun n m h => congrArg (fun x => 1 + -x) (hF n m h)) hm
    (fun n => (abs_add_le _ _).trans (add_le_add (h1 n) (hn n)))
  have hr := sub_nonneg.mpr (partition_ratio_le_one G J K I hK hKJ hI)
  have pp := mul_nonneg hr (observe_nonneg G K A hK hp)
  have mm := mul_nonneg hr (observe_nonneg G K A hK hm)
  rw [observe_add _ _ _ _ _ h1 hBound, observe_add _ _ _ _ _ h1 hBound,
      observe_one, observe_one] at p
  rw [observe_add _ _ _ _ _ h1 hn, observe_add _ _ _ _ _ h1 hn,
      observe_one, observe_one, observe_neg, observe_neg] at m
  rw [observe_add _ _ _ _ _ h1 hBound, observe_one] at pp
  rw [observe_add _ _ _ _ _ h1 hn, observe_one, observe_neg] at mm
  apply abs_le.mpr
  constructor
  · linarith only [p, mm]
  · linarith only [m, pp]

/-- Ratios telescope through intermediate strengths. -/
theorem partition_ratio_trans (G : Bonds E V) (J K L : E → ℝ) (I : E → Prop)
    (hK : ∀ e, 0 ≤ K e) :
    partition_ratio G J K I * partition_ratio G K L I = partition_ratio G J L I := by
  unfold partition_ratio
  have hz := mul_pos (Z_pos G K hK) (Z_pos G _ (eraseBonds_nonneg I K hK))
  rw [div_mul_div_comm]
  calc
    _ = (Z G L 0 * Z G (eraseBonds I J) 0) * (Z G K 0 * Z G (eraseBonds I K) 0) /
        ((Z G J 0 * Z G (eraseBonds I L) 0) * (Z G K 0 * Z G (eraseBonds I K) 0)) := by
      congr 1 <;> ac_rfl
    _ = _ := mul_div_mul_right _ _ hz.ne'

/-- The partition loss for any partial reduction on O is bounded by the
full-deletion crossing event measured under the two sourceless currents. -/
theorem partition_ratio_crossing (G : Bonds E V) (J K : E → ℝ) (I O : E → Prop)
    (L R : V → Prop) (hK : ∀ e, 0 ≤ K e) (hKJ : K ≤ J)
    (hO : ∀ e, ¬O e → K e = J e) (hIO : ∀ e, I e → ¬O e)
    (hi : ∀ e, I e → L (G.left e)) (ho : ∀ e, O e → R (G.left e)) :
    1 - partition_ratio G J K I ≤
      pairW G J (eraseBonds (fun e => I e ∨ O e) J) 0 0
        (onTotal (fun N => ¬Separated G N L R) (fun _ _ => 1)) := by
  have hJ (e : E) := (hK e).trans (hKJ e)
  have he : eraseBonds O J ≤ K := by
    intro e
    by_cases h : O e
    · simpa [eraseBonds, replaceOn, h] using hK e
    · simp [eraseBonds, replaceOn, h, hO e h]
  have hi' (e : E) (h : I e) : eraseBonds O J e = K e := by
    simp [eraseBonds, replaceOn, hIO e h, hO e (hIO e h)]
  have hle := partition_ratio_le_one G K _ I (eraseBonds_nonneg _ _ hJ) he hi'
  have hc := mul_le_of_le_one_right (partition_ratio_pos G J K I hJ hK).le hle
  rw [partition_ratio_trans G J K _ I hK] at hc
  have hu : eraseBonds I (eraseBonds O J) = eraseBonds (fun e => I e ∨ O e) J := by
    funext e
    by_cases ha : I e <;> by_cases hb : O e <;> simp [eraseBonds, replaceOn, ha, hb]
  have hf := (partition_bounds G J I O L R hJ hIO hi ho).1
  unfold partition_ratio at hc ⊢
  rw [hu] at hc
  exact sub_le_comm.mp (hf.trans hc)

/-- Finite form of the comparison used on each arm of `eq:gapinsert`.
All constants are explicit. Only the missing correlation mass and the
geometric crossing probability remain to be estimated. -/
theorem sgdom_tv_crossing (G : Bonds E V) (J K : E → ℝ) (I O : E → Prop)
    (L R : V → Prop) (A : Bits V) (F : Counts E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (hKJ : K ≤ J)
    (hO : ∀ e, ¬O e → K e = J e) (hIO : ∀ e, I e → ¬O e)
    (hi : ∀ e, I e → L (G.left e)) (ho : ∀ e, O e → R (G.left e))
    (hF : Observes I F) (hBound : ∀ n, |F n| ≤ 1) :
    |observe G J A F - observe G K A F| ≤
      correlation G J A - correlation G K A +
        2 * pairW G J (eraseBonds (fun e => I e ∨ O e) J) 0 0
          (onTotal (fun N => ¬Separated G N L R) (fun _ _ => 1)) * correlation G K A := by
  apply (sgdom_tv G J K I A F hK hKJ (fun e h => hO e (hIO e h)) hF hBound).trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (partition_ratio_crossing G J K I O L R hK hKJ hO hIO hi ho) zero_le_two)
    (div_nonneg (Z_nonneg G K A hK) (Z_pos G K hK).le)

end
end IsingCurrent
