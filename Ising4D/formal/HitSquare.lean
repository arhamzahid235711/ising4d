import Ising4D.formal.Simultaneous
import Ising4D.formal.TwoVisit

/-!
# A square of ordinary hit probabilities

Keep the first hit as a test when a second hit is marked. Switch both
marked visits and retain the unnormalised law of the first hit. The
only quantitative inputs in the final estimate are a local comparison
for the switched marks and a deterministic leaf bound.
-/

namespace IsingCurrent.HitSquare

open Finset CurrentSwitch Ordered Triple ConnectedHit Simultaneous
open scoped Classical
noncomputable section

variable {V : Type*}

def seen (P : Set V) (v : V) : ℝ := if v ∈ P then 1 else 0

theorem seen_nonneg (P : Set V) (v : V) : 0 ≤ seen P v := by
  unfold seen
  split <;> simp

theorem seen_mono {P Q : Set V} (h : P ⊆ Q) (v : V) : seen P v ≤ seen Q v := by
  by_cases hv : v ∈ P
  · simp [seen,hv,h hv]
  · simpa [seen,hv] using seen_nonneg Q v

variable [Fintype V]

def count (P L : Set V) : ℝ := ∑ v, seen P v * seen L v

def price (P L : Set V) : ℝ := (count P L)⁻¹

theorem count_one {P L : Set V} (h : ¬Disjoint L P) : 1 ≤ count P L := by
  obtain ⟨v,hl,hp⟩ := Set.not_disjoint_iff.mp h
  have h1 : seen P v * seen L v = 1 := by simp [seen,hp,hl]
  rw [← h1]
  exact single_le_sum (f := fun w => seen P w * seen L w)
    (fun w _ => mul_nonneg (seen_nonneg _ _) (seen_nonneg _ _)) (mem_univ v)

theorem count_zero {P L : Set V} (h : Disjoint L P) : count P L = 0 := by
  refine sum_eq_zero fun v _ => ?_
  by_cases hl : v ∈ L
  · simp [seen, Set.disjoint_left.mp h hl]
  · simp [seen,hl]

theorem price_bounds (P L : Set V) : 0 ≤ price P L ∧ price P L ≤ 1 := by
  by_cases h : Disjoint L P
  · simp [price,count_zero h]
  · have h1 := count_one h
    exact ⟨inv_nonneg.mpr (zero_le_one.trans h1), inv_le_one_of_one_le₀ h1⟩

theorem price_local {P L U W : Set V} (hp : U ⊆ P) (hl : W ⊆ L) (h : ¬ Disjoint W U) :
    price P L ≤ price U W := by
  rw [price,price,← one_div,← one_div]
  refine one_div_le_one_div_of_le (zero_lt_one.trans_le (count_one h)) ?_
  exact sum_le_sum fun v _ =>
    mul_le_mul (seen_mono hp v) (seen_mono hl v) (seen_nonneg _ _) (seen_nonneg _ _)

theorem mark_total (P L : Set V) :
    ∑ v, seen P v * seen L v * price P L = flag P L := by
  rw [← sum_mul,flag]
  change count P L * (count P L)⁻¹ = _
  split
  · rename_i h
    rw [count_zero h,zero_mul]
  · rename_i h
    exact mul_inv_cancel₀ (zero_lt_one.trans_le (count_one h)).ne'

def atSite (C : Kernel V) (v : V) (P : Set V) : ℝ := C ∅ P * seen P v

def previous (U : Set V → ℝ) (K : Set V) : ℝ := ∑ P, U P * flag P K

/-- The law U is the switched first component at the marked site.
The test against K retains the earlier hit. -/
def mark (U W : Set V → ℝ) (K : Set V) : ℝ :=
  ∑ P, U P * flag P K * ∑ L, W L * price P L

def score (g : V → ℝ) (P : Set V) : ℝ := ∑ v, g v * seen P v

def errors (A : Kernel V) (e : V → Set V → ℝ) : ℝ :=
  ∑ K, A ∅ K * ∑ v, e v K

theorem mark_sum (C A : Kernel V) (K : Set V) :
    ∑ v, mark (atSite C v) (atSite A v) K = ∑ P, C ∅ P * flag P K * hit A P := by
  unfold mark
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  simp only [atSite, hit, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun L _ => ?_
  rw [← mark_total P L, mul_sum, mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem square_eq (C A : Kernel V) :
    square C A = ∑ K, A ∅ K * ∑ v, mark (atSite C v) (atSite A v) K := by
  simp only [mark_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sq,← mul_assoc,show hit A P = ∑ K, A ∅ K * flag P K from rfl, mul_sum]
  exact sum_congr rfl fun K _ => by ring

theorem previous_sum (C A : Kernel V) (g : V → ℝ) :
    (∑ K, A ∅ K * ∑ v, g v * previous (atSite C v) K) =
      ∑ P, C ∅ P * (hit A P * score g P) := by
  have h (K : Set V) : (∑ v, g v * previous (atSite C v) K) =
      ∑ P, C ∅ P * flag P K * score g P := by
    simp only [previous,atSite,score,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun P _ => sum_congr rfl fun v _ => by ring
  simp only [h,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [show hit A P = ∑ K, A ∅ K * flag P K from rfl,sum_mul,mul_sum]
  exact sum_congr rfl fun K _ => by ring

/-- Absorb half the square after averaging. The error is the original
weighted sum of mark errors, without a division by a hit probability. -/
theorem absorb {C A : Kernel V} (hC : Positive C) (hA : Positive A)
    (g : V → ℝ) (e : V → Set V → ℝ)
    (hs : ∀ v K, mark (atSite C v) (atSite A v) K ≤
                 g v * previous (atSite C v) K + e v K) :
    square C A ≤ (∑ P, C ∅ P * score g P ^ 2) + 2 * errors A e := by
  have h : square C A ≤ (∑ P, C ∅ P * (hit A P * score g P)) + errors A e := by
    rw [square_eq, ← previous_sum, errors, ← sum_add_distrib]
    refine sum_le_sum fun K _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => hs v K) (hA ∅ K)
  have h' : 2 * (∑ P, C ∅ P * (hit A P * score g P)) ≤
      square C A + (∑ P, C ∅ P * score g P ^ 2) := by
    rw [mul_sum,square,← sum_add_distrib]
    refine sum_le_sum fun P _ => ?_
    have h0 := mul_nonneg (hC ∅ P) (sq_nonneg (hit A P - score g P))
    nlinarith only [h0]
  linarith only [h,h']

omit [Fintype V] in
theorem flag_le_one (P K : Set V) : flag P K ≤ 1 := by
  unfold flag
  split <;> simp

/-- A site discarded before or after switching costs at most its
two visit masses. This also handles zero source sectors. -/
theorem crude {U W : Set V → ℝ} (hU : ∀ P, 0 ≤ U P) (hW : ∀ L, 0 ≤ W L) (K : Set V) :
    mark U W K ≤ (∑ P, U P) * ∑ L, W L := by
  rw [mark, sum_mul]
  refine sum_le_sum fun P _ => ?_
  have hw : (∑ L, W L * price P L) ≤ ∑ L, W L :=
    sum_le_sum fun L _ => mul_le_of_le_one_right (hW L) (price_bounds P L).2
  exact mul_le_mul (mul_le_of_le_one_right (hU P) (flag_le_one P K)) hw
    (sum_nonneg fun L _ => mul_nonneg (hW L) (price_bounds P L).1) (hU P)

def both (U : Set V → ℝ) (v w : V) : ℝ := ∑ P, U P * (seen P v * seen P w)

theorem second_eq (U : Set V → ℝ) (g : V → ℝ) :
    (∑ P, U P * score g P ^ 2) = ∑ v, ∑ w, g v * g w * both U v w := by
  simp only [score, sq, both, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun P _ => by ring

variable {E : Type*} [Fintype E] [DecidableEq V] (G : Bonds E V) (J : E → ℝ)

/-- Specified component in two independent arms rooted at v with one
fixed and one weighted terminal. There is no division by G(c,v). -/
def switched (h : V → ℝ) (c v : V) (P : Set V) : ℝ :=
  ∑ x, h x * eventMass G J (pair v c) (pair v x) (fun N => cluster G N v = P)

theorem atSite_eq (h : V → ℝ) (c v : V) :
    atSite (armLaw G J h c) v = switched G J h c v := by
  ext P
  rw [atSite,arm_empty,arm,switched,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← current_marked_cluster]
  by_cases hv : v ∈ P <;> simp [seen,hv]

theorem switched_nonneg (h : V → ℝ) (c v : V) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (P : Set V) : 0 ≤ switched G J h c v P := by
  rw [← atSite_eq]
  exact mul_nonneg (arm_positive G J h c hJ hh _ _) (seen_nonneg P v)

theorem switched_sum (h : V → ℝ) (c v : V) :
    ∑ P, switched G J h c v P = correlation G J (pair c v) * amount G J h v ∅ := by
  simp only [switched, ← current_marked_cluster]
  rw [sum_comm,amount,row,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, clusterMass_visit, remaining_empty]
  ring

theorem switched_crude (h k : V → ℝ) (c a v : V) (K : Set V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) :
    mark (switched G J h c v) (switched G J k a v) K ≤
      correlation G J (pair c v) * amount G J h v ∅ *
      (correlation G J (pair a v) * amount G J k v ∅) := by
  rw [← switched_sum,← switched_sum]
  exact crude (switched_nonneg G J h c v hJ hh) (switched_nonneg G J k a v hJ hk) K

def branch (h : V → ℝ) (c v w : V) : ℝ :=
  correlation G J (pair c v) * correlation G J (pair v w) * amount G J h w ∅

theorem both_le (h : V → ℝ) (c v w : V) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    both (armLaw G J h c ∅) v w ≤ branch G J h c v w + branch G J h c w v := by
  simp only [both,arm_empty,arm,branch,amount,row,remaining_empty,sum_mul,mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h0 := mul_le_mul_of_nonneg_left (clusterMass_two_visit G J c x v w hJ) (hh x)
  refine le_trans ?_ (h0.trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun P _ => le_of_eq ?_
  by_cases hv : v ∈ P <;> by_cases hw : w ∈ P <;> simp [seen,hv,hw]

def leaf (g : V → ℝ) (v : V) : ℝ := ∑ w, g w * correlation G J (pair v w)

theorem branch_sum (h g : V → ℝ) (c : V) (hJ : ∀ e, 0 ≤ J e)
    (hg : ∀ v, 0 ≤ g v) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hr : ∀ v, amount G J h v ∅ ≤ M)
    (hc : leaf G J g c ≤ L)
    (hl : ∀ v, 0 < g v → leaf G J g v ≤ L) :
    (∑ v, ∑ w, g v * g w * branch G J h c v w) ≤ M * L ^ 2 := by
  calc
    _ ≤ ∑ v, g v * correlation G J (pair c v) * (M * L) := by
      refine sum_le_sum fun v _ => ?_
      rcases (hg v).eq_or_lt with hv|hv
      · simp [← hv]
      have hv0 := mul_nonneg (hg v) (correlation_nonneg G J (pair c v) hJ)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hl v hv) hM) hv0)
      rw [leaf,mul_sum,mul_sum]
      refine sum_le_sum fun w _ => ?_
      have hw := mul_nonneg (hg w) (correlation_nonneg G J (pair v w) hJ)
      have h0 := mul_le_mul_of_nonneg_left (hr w) (mul_nonneg hv0 hw)
      unfold branch
      linarith only [h0]
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hM hL)).trans_eq (by ring)

theorem second_le (h g : V → ℝ) (c : V) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hg : ∀ v, 0 ≤ g v) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hr : ∀ v, amount G J h v ∅ ≤ M)
    (hc : leaf G J g c ≤ L)
    (hl : ∀ v, 0 < g v → leaf G J g v ≤ L) :
    (∑ P, armLaw G J h c ∅ P * score g P ^ 2) ≤ 2 * M * L ^ 2 := by
  rw [second_eq]
  have hf (v w : V) := mul_le_mul_of_nonneg_left (both_le G J h c v w hJ hh)
    (mul_nonneg (hg v) (hg w))
  refine (sum_le_sum fun v _ => sum_le_sum fun w _ => hf v w).trans ?_
  simp only [mul_add, sum_add_distrib]
  have he : (∑ v, ∑ w, g v * g w * branch G J h c w v) =
      ∑ v, ∑ w, g v * g w * branch G J h c v w := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [mul_comm (g w)]
  rw [he]
  linarith only [branch_sum G J h g c hJ hg hL hM hr hc hl]

/-- The ordinary square uses a comparison at each switched mark v
with the first hit against K kept in its original unnormalised law.
For discarded sites use switched_crude. -/
theorem current_square (h k g : V → ℝ) (c a : V) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) (hg : ∀ v, 0 ≤ g v) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hr : ∀ v, amount G J h v ∅ ≤ M)
    (hc : leaf G J g c ≤ L) (hl : ∀ v, 0 < g v → leaf G J g v ≤ L)
    (e : V → Set V → ℝ)
    (hs : ∀ v K, mark (switched G J h c v) (switched G J k a v) K ≤
        g v * previous (switched G J h c v) K + e v K) :
    square (armLaw G J h c) (armLaw G J k a) ≤
      2 * M * L ^ 2 + 2 * errors (armLaw G J k a) e := by
  have h1 := arm_positive G J h c hJ hh
  have h2 := arm_positive G J k a hJ hk
  refine (absorb h1 h2 g e ?_).trans
    (add_le_add (second_le G J h g c hJ hh hg hL hM hr hc hl) le_rfl)
  simp_rw [atSite_eq]
  exact hs

end
end IsingCurrent.HitSquare
