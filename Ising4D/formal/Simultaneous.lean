import Ising4D.formal.ConnectedHit
import Ising4D.formal.ClusterInclusion

/-!
# Removing depleted arms from the quadratic loss estimate

After deleting K the mass of each precise component avoiding K can
only increase. Subtracting such avoidance masses from the full row
retains the earlier loss as part of the bound. This reduces all terms
to ordinary full-graph hit probabilities before using estimates of the
intersection distribution.

The final finite current inequalities use the actual six square
moments. An asymptotic estimate of these moments is a separate issue.
-/

namespace IsingCurrent.Simultaneous

open Finset CurrentSwitch Ordered Triple ConnectedHit
open scoped Classical
noncomputable section

variable {V : Type*}

theorem flag_nonneg (P K : Set V) : 0 ≤ flag P K := by
  unfold flag
  split <;> simp

theorem flag_symm (P K : Set V) : flag P K = flag K P := by
  rw [flag,flag,disjoint_comm]

theorem flag_union (P Q K : Set V) : flag (P ∪ Q) K ≤ flag P K + flag Q K := by
  by_cases h : Disjoint K P <;> by_cases l : Disjoint K Q <;>
    simp [flag,Set.disjoint_union_right,h,l]

variable [Fintype V]

/-- Hit mass of a supplemented arm, using the full graph. -/
def hit (A : Kernel V) (P : Set V) : ℝ := ∑ K, A ∅ K * flag P K

def square (A B : Kernel V) : ℝ := ∑ K, A ∅ K * hit B K ^ 2

def six (A B C : Kernel V) : ℝ :=
  square A B + square A C + square B A + square B C + square C A + square C B

def ordinary (A B : Kernel V) (P : Set V) : ℝ :=
  (∑ K, A ∅ K * flag P K * hit B K) + (∑ L, B ∅ L * flag P L * hit A L) + hit A P * hit B P

def Positive (A : Kernel V) : Prop := ∀ S K, 0 ≤ A S K

def Avoiding (A : Kernel V) : Prop := ∀ S K, Disjoint K S → A ∅ K ≤ A S K

theorem hit_nonneg {A : Kernel V} (hA : Positive A) (P : Set V) : 0 ≤ hit A P :=
  sum_nonneg fun _ _ => mul_nonneg (hA _ _) (flag_nonneg _ _)

theorem hit_union {A : Kernel V} (hA : Positive A) (K P : Set V) :
    hit A (K ∪ P) ≤ hit A K + hit A P := by
  unfold hit
  rw [← sum_add_distrib]
  refine sum_le_sum fun L _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (flag_union K P L) (hA _ _)

/-- Equation depletedhit. The second term uses the actual depleted
component measure, including all its original row weights. -/
theorem depleted_hit {B : Kernel V} {q : Set V → ℝ} (hB : Positive B)
    (hb : Avoiding B) (hs : ∀ S, ∑ L, B S L = q S) (K P : Set V) :
    q ∅ - q K + (∑ L, B K L * flag P L) ≤ hit B (K ∪ P) := by
  rw [← hs, ← hs, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun L _ => ?_
  by_cases hk : Disjoint L K
  · by_cases hp : Disjoint L P
    · simp [flag,Set.disjoint_union_right,hk,hp,hb K L hk]
    · simp [flag,Set.disjoint_union_right,hk,hp]
  · by_cases hp : Disjoint L P <;> simp [flag,Set.disjoint_union_right,hk,hp,hB K L]

theorem deficit_le {A : Kernel V} {p : Set V → ℝ} (hA : Positive A)
    (ha : Avoiding A) (hs : ∀ S, ∑ K, A S K = p S) (P : Set V) :
    p ∅ - p P ≤ hit A P := by
  have h := depleted_hit hA ha hs P ∅
  simpa [flag] using h

/-- The attempted substitution of the original arm law on all outcomes
is unnecessary. Only the avoided outcomes enter the subtraction. -/
theorem ordinary_bound {A B : Kernel V} {p q : Set V → ℝ}
    (hA : Positive A) (hB : Positive B) (ha : Avoiding A) (hb : Avoiding B)
    (hp : ∀ S, ∑ K, A S K = p S) (hq : ∀ S, ∑ L, B S L = q S) (P : Set V) :
    costs A B p q P ≤ ordinary A B P := by
  have h1 : (∑ K, A ∅ K * flag P K * (q ∅ - q K)) +
      (∑ K, ∑ L, A ∅ K * B K L * flag P K * flag P L) ≤
      (∑ K, A ∅ K * flag P K * hit B K) + hit A P * hit B P := by
    rw [← sum_add_distrib, show hit A P = ∑ K, A ∅ K * flag P K from rfl,
      sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun K _ => ?_
    have hn := mul_nonneg (hA ∅ K) (flag_nonneg P K)
    have h := mul_le_mul_of_nonneg_left
      ((depleted_hit hB hb hq K P).trans (hit_union hB K P)) hn
    rw [mul_add, mul_add, mul_sum] at h
    refine le_trans ?_ h
    exact add_le_add le_rfl (sum_le_sum fun L _ => le_of_eq (by ring))
  have h2 := sum_le_sum (s := univ) fun L _ =>
    mul_le_mul_of_nonneg_left (deficit_le hA ha hp L) (mul_nonneg (hB ∅ L) (flag_nonneg P L))
  unfold costs ordinary
  linarith only [h1,h2]

theorem two_product (A B C : Kernel V) (hA : Positive A) :
    2 * (∑ K, A ∅ K * hit B K * hit C K) ≤ square A B + square A C := by
  unfold square
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun K _ => ?_
  have h := mul_nonneg (hA ∅ K) (sq_nonneg (hit B K - hit C K))
  nlinarith only [h]

theorem swap_average (A B C : Kernel V) :
    (∑ P, C ∅ P * ∑ K, A ∅ K * flag P K * hit B K) =
      ∑ K, A ∅ K * hit C K * hit B K := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun K _ => ?_
  rw [show hit C K = ∑ P, C ∅ P * flag K P from rfl, mul_sum, sum_mul]
  refine sum_congr rfl fun P _ => ?_
  rw [flag_symm K P]
  ring

theorem ordinary_six (A B C : Kernel V) (hA : Positive A) (hB : Positive B) (hC : Positive C) :
    2 * integral (C ∅) (ordinary A B) ≤ six A B C := by
  simp only [integral,ordinary,mul_add,sum_add_distrib]
  rw [swap_average,swap_average]
  have h3 : 2 * (∑ P, C ∅ P * (hit A P * hit B P)) ≤ square C A + square C B := by
    simp_rw [← mul_assoc]
    exact two_product C A B hC
  unfold six
  linarith only [two_product A C B hA,two_product B C A hB,h3]

theorem marginal {A B C : Kernel V} {q : Set V → ℝ} (hA : Positive A)
    (hq : ∀ K, ∑ L, B K L = q K) (hme : Antitone q) :
    (∑ K, ∑ L, A ∅ K * B K L * hit C K ^ 2) ≤ q ∅ * square A C := by
  rw [square, mul_sum]
  refine sum_le_sum fun K _ => ?_
  rw [← sum_mul, ← mul_sum, hq]
  rw [mul_comm (A ∅ K), mul_assoc]
  exact mul_le_mul_of_nonneg_right (hme (Set.empty_subset K)) (mul_nonneg (hA _ _) (sq_nonneg _))

theorem marginal_two {A B C : Kernel V} {p : Set V → ℝ} (hB : Positive B)
    (he : Exchange A B) (hp : ∀ K, ∑ L, A K L = p K) (hme : Antitone p) :
    (∑ K, ∑ L, A ∅ K * B K L * hit C L ^ 2) ≤ p ∅ * square B C := by
  rw [sum_comm]
  refine le_trans ?_ (marginal hB hp hme)
  refine sum_le_sum fun L _ => sum_le_sum fun K _ => ?_
  have h := he ∅ K L
  rw [Set.empty_union, Set.empty_union] at h
  rw [h]

theorem joint_square {A B C : Kernel V} {p q r : Set V → ℝ}
    (hA : Positive A) (hB : Positive B) (hC : Positive C)
    (hc : Avoiding C) (he : Exchange A B)
    (hp : ∀ S, ∑ K, A S K = p S) (hq : ∀ S, ∑ K, B S K = q S)
    (hr : ∀ S, ∑ K, C S K = r S)
    (hm : Antitone p) (hn : Antitone q) (ho : Antitone r) :
    expose A (expose B (fun S => (r ∅ - r S) ^ 2)) ∅ ≤
      2 * q ∅ * square A C + 2 * p ∅ * square B C := by
  have h (K L : Set V) : (r ∅ - r (K ∪ L)) ^ 2 ≤ 2 * hit C K ^ 2 + 2 * hit C L ^ 2 := by
    have h0 := sub_nonneg.mpr (ho (Set.empty_subset (K ∪ L)))
    have h1 := (deficit_le hC hc hr (K ∪ L)).trans (hit_union hC K L)
    have h2 := pow_le_pow_left₀ h0 h1 2
    nlinarith only [h2,sq_nonneg (hit C K - hit C L)]
  calc
    _ ≤ ∑ K, ∑ L, (2 * (A ∅ K * B K L * hit C K ^ 2) +
          2 * (A ∅ K * B K L * hit C L ^ 2)) := by
      simp only [expose, Set.empty_union, mul_sum]
      refine sum_le_sum fun K _ => sum_le_sum fun L _ => ?_
      have hz := mul_le_mul_of_nonneg_left (h K L) (mul_nonneg (hA ∅ K) (hB K L))
      linarith only [hz]
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum]
      linarith only [marginal (C := C) hA hq hn, marginal_two (C := C) hB he hp hm]

section Currents

variable {E : Type*} [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ)

omit [Fintype V] in
theorem depleted_nonneg (S : Set V) (a x : V) (K : Set V) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ depletedMass G J S a x K := by
  unfold depletedMass
  split
  · exact le_rfl
  · exact clusterMass_nonneg _ _ _ _ _ (eraseSites_nonneg _ _ _ hJ)

theorem point_avoiding (a x : V) (hJ : ∀ e, 0 ≤ J e) : Avoiding (point G J a x) := by
  intro S K hd
  unfold point
  rw [depleted_empty]
  by_cases hz : clusterMass G J a x K = 0
  · rw [hz]
    exact depleted_nonneg _ _ _ _ _ _ hJ
  obtain ⟨ha,hx⟩ := clusterMass_support G J a x K hz
  have hp : ¬ (a ∈ S ∨ x ∈ S) := not_or.mpr
    ⟨Set.disjoint_left.mp hd ha,Set.disjoint_left.mp hd hx⟩
  rw [depletedMass, if_neg hp]
  refine clusterMass_antitone G J _ a x K ha hx (eraseSites_nonneg G S J hJ) ?_ ?_
  · intro e
    by_cases hi : incident G S e <;> simp [eraseSites,eraseBonds,replaceOn,hi,hJ]
  · intro e hl hr
    have h : ¬ incident G S e := not_or.mpr
      ⟨Set.disjoint_left.mp hd hl,Set.disjoint_left.mp hd hr⟩
    simp [eraseSites,eraseBonds,replaceOn,h]

theorem arm_positive (h : V → ℝ) (a : V) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    Positive (armLaw G J h a) := by
  intro S K
  exact sum_nonneg fun x _ => mul_nonneg (hh x) (depleted_nonneg G J S a x K hJ)

theorem arm_avoiding (h : V → ℝ) (a : V) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    Avoiding (armLaw G J h a) := by
  intro S K hd
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point_avoiding G J a x hJ S K hd) (hh x)

theorem arm_total (h : V → ℝ) (a : V) (hJ : ∀ e, 0 ≤ J e) (S : Set V) :
    ∑ K, armLaw G J h a S K = amount G J h a S :=
  source_mass (depletedMass G J) (remaining G J) (depleted_sum G J hJ) h a S

theorem arm_empty (h : V → ℝ) (a : V) :
    armLaw G J h a ∅ = arm (clusterMass G J) h a := by
  simp only [armLaw, source, depleted_empty]

theorem amount_nonneg (h : V → ℝ) (a : V) (S : Set V) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    0 ≤ amount G J h a S :=
  sum_nonneg fun x _ => mul_nonneg (hh x) (remaining_nonneg _ _ _ _ _ hJ)

/-- The deterministic bound eq:hittree for every deletion set P. -/
theorem costs_le (h k : V → ℝ) (a b : V) (P : Set V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    hitCosts G J h k a b P ≤ ordinary (armLaw G J h a) (armLaw G J k b) P :=
  ordinary_bound (arm_positive _ _ _ _ hJ hh) (arm_positive _ _ _ _ hJ hk)
    (arm_avoiding _ _ _ _ hJ hh) (arm_avoiding _ _ _ _ hJ hk)
    (arm_total _ _ _ _ hJ) (arm_total _ _ _ _ hJ) P

/-- Equation ordinarysix. The deletion rule may retain any subset of
the sampled arm. -/
theorem current_six (h k l : V → ℝ) (c a b : V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) (hl : ∀ x, 0 ≤ l x)
    (T : Set V → Set V) (hT : ∀ P, T P ⊆ P) :
    let A := armLaw G J k a
    let B := armLaw G J l b
    let C := armLaw G J h c
    2 * integral (arm (clusterMass G J) h c) (fun P => jointDeficit G J k l a b (T P)) ≤
      six A B C := by
  dsimp only
  rw [← arm_empty]
  have hA := arm_positive G J k a hJ hk
  have hB := arm_positive G J l b hJ hl
  have hC := arm_positive G J h c hJ hh
  refine le_trans ?_ (ordinary_six _ _ _ hA hB hC)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun P _ => ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left
    ((subset_bound G J k l a b P (T P) hJ hk hl (hT P)).2.trans
      (costs_le G J k l a b P hJ hk hl)) (hC ∅ P)

omit [DecidableEq V] in
private theorem expose_square_nonneg (A : Kernel V) (r : Set V → ℝ) (hA : Positive A) :
    0 ≤ expose A (fun S => (r ∅ - r S) ^ 2) ∅ :=
  sum_nonneg fun K _ => mul_nonneg (hA ∅ K) (sq_nonneg _)

/-- Equation markedsix. Use three component exchanges, retaining the
true double-deletion mass until its marginals are taken. The row at the
mark need not be a probability and may vanish. -/
theorem current_marked_six (h k l : V → ℝ) (c a b : V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) (hl : ∀ x, 0 ≤ l x)
    (T : Set V → Set V) (hT : ∀ P, T P ⊆ P) :
    let A := armLaw G J k a
    let B := armLaw G J l b
    let C := armLaw G J h c
    integral (marked (clusterMass G J) h c) (fun P => jointDeficit G J k l a b (T P)) ≤
      amount G J h c ∅ * six A B C + 2 * amount G J l b ∅ * square A C +
        2 * amount G J k a ∅ * square B C := by
  let A := armLaw G J k a
  let B := armLaw G J l b
  let C := armLaw G J h c
  let p := amount G J k a
  let q := amount G J l b
  let r := amount G J h c
  let f := fun S => (r ∅ - r S) ^ 2
  let U := arm (clusterMass G J) h c
  let M := marked (clusterMass G J) h c
  let R := jointDeficit G J k l a b
  have hA : Positive A := arm_positive _ _ _ _ hJ hk
  have hB : Positive B := arm_positive _ _ _ _ hJ hl
  have hC : Positive C := arm_positive _ _ _ _ hJ hh
  have hX : Exchange A B :=
    exchange_source (depletedMass G J) (depleted_exchange G J hJ) k l a b
  have h1 : 2 * integral U R ≤ six A B C :=
    current_six G J h k l c a b hJ hh hk hl id (fun _ => le_rfl)
  have h2 : expose A (expose B f) ∅ ≤ 2 * q ∅ * square A C + 2 * p ∅ * square B C :=
    joint_square hA hB hC (arm_avoiding _ _ _ _ hJ hh) hX
      (arm_total G J k a hJ) (arm_total G J l b hJ) (arm_total G J h c hJ)
      (row_antitone G J k a hJ hk) (row_antitone G J l b hJ hl) (row_antitone G J h c hJ hh)
  have h3 : integral M R + q ∅ * expose A f ∅ + p ∅ * expose B f ∅ =
      2 * r ∅ * integral U R + expose A (expose B f) ∅ :=
    current_joint G J h k l c a b hJ
  have h4 : 0 ≤ q ∅ * expose A f ∅ :=
    mul_nonneg (amount_nonneg _ _ _ _ _ hJ hl) (expose_square_nonneg A r hA)
  have h5 : 0 ≤ p ∅ * expose B f ∅ :=
    mul_nonneg (amount_nonneg _ _ _ _ _ hJ hk) (expose_square_nonneg B r hB)
  have h6 : r ∅ * (2 * integral U R) ≤ r ∅ * six A B C :=
    mul_le_mul_of_nonneg_left h1 (amount_nonneg _ _ _ _ _ hJ hh)
  have h7 : integral M (fun P => R (T P)) ≤ integral M R :=
    sum_le_sum fun P _ => mul_le_mul_of_nonneg_left
      (deficit_mono G J k l a b hJ hk hl (hT P))
      (current_marked_nonneg G J h c P hJ hh)
  change integral M (fun P => R (T P)) ≤
    r ∅ * six A B C + 2 * q ∅ * square A C + 2 * p ∅ * square B C
  linarith only [h2,h3,h4,h5,h6,h7]

end Currents

end
end IsingCurrent.Simultaneous
