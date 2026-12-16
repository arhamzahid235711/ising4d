import Ising4D.formal.HitRetained

/-!
# Summing the finite square comparison

The first independent hit is kept as a detector unless that arm enters
the exclusion ball surrounding the mark. Its cost is bounded by the
sum of ordinary one-visit weights in the ball. Both this cost and the
joints in the gap comparison retain both pole weights.
-/

namespace IsingCurrent.HitProduct

open Finset CurrentSwitch ConnectedHit Simultaneous Ordered HitSquare HitDetector Detector Price
open scoped Classical
noncomputable section

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable {G : Bonds E V} {J : E → ℝ} {a c v : V} {u h k : V → ℝ}
variable {I O : E → Prop} {ε p q : ℝ}

variable {C τ η : ℝ} {d R : ℕ}

/-- Number of candidate sites in K too near the marked vertex. -/
def closeCount (f : V → ℕ) (R : ℕ) (K : Set V) :=
  ∑ y with f y < R, seen K y

omit [DecidableEq V] in
theorem closeCount_nonneg (f : V → ℕ) (R : ℕ) (K : Set V) : 0 ≤ closeCount f R K :=
  sum_nonneg fun y _ => seen_nonneg K y

omit [DecidableEq V] in
theorem closeCount_one (f : V → ℕ) (R : ℕ) (K : Set V) (h : ¬ ∀ y ∈ K, R ≤ f y) :
    1 ≤ closeCount f R K := by
  push_neg at h
  obtain ⟨y,hy,hr⟩ := h
  have h' := single_le_sum (s := univ.filter (fun y => f y < R)) (f := seen K)
    (fun z _ => seen_nonneg K z) (mem_filter.mpr ⟨mem_univ y,hr⟩)
  simpa only [seen,if_pos hy] using h'

theorem closeCount_sum (hu : ∀ v, Row G J v u) (a : V) (f : V → ℕ) (R : ℕ)
    (w : V → ℝ) (hw : ∀ y, correlation G J (pair a y) ≤ w y) :
    (∑ K, armLaw G J u a ∅ K * closeCount f R K) ≤ ∑ y with f y < R, w y := by
  simp only [closeCount,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  change (∑ K, atSite (armLaw G J u a) y K) ≤ w y
  rw [atSite_eq,switched_sum]
  exact (mul_le_of_le_one_right (correlation_nonneg _ _ _ (hu y).bonds)
    (hu y).mass).trans (hw y)

def markWeight (B : Prop) (q C : ℝ) := if B then q*C else 0

def errorAt (B : Prop) (p q A : ℝ) (f : V → ℕ) (R : ℕ) (K : Set V) :=
  if B then p*q*(A + closeCount f R K) else p*q

theorem errorAt_sum (hu : ∀ v, Row G J v u) (a : V) (f : V → ℕ) (R : ℕ)
    (w : V → ℝ) (hw : ∀ y, correlation G J (pair a y) ≤ w y)
    (B : Prop) (hp : 0 ≤ p) (hq : 0 ≤ q) (hA : 0 ≤ τ)
    (he : B → (∑ y with f y < R, w y) ≤ η) :
    (∑ K, armLaw G J u a ∅ K * errorAt B p q τ f R K) ≤
      (if B then p*q else 0)*(τ+η) + (if ¬ B then p*q else 0) := by
  have hm : (∑ K, armLaw G J u a ∅ K) ≤ 1 := by
    rw [arm_total G J u a (hu a).bonds]
    exact (hu a).mass
  by_cases hB : B
  · simp only [errorAt,if_pos hB,if_neg (not_not.mpr hB),add_zero]
    have ht := add_le_add (mul_le_of_le_one_left hA hm) ((closeCount_sum hu a f R w hw).trans
      (he hB))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (mul_nonneg hp hq))
    rw [sum_mul,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp only [errorAt,if_neg hB,if_pos hB,zero_mul,zero_add]
    rw [← sum_mul]
    exact mul_le_of_le_one_left (mul_nonneg hp hq) hm

/-- Sufficient data at a single retained mark. -/
structure AtMark (G : Bonds E V) (J : E → ℝ) (u : V → ℝ)
    (c a v : V) (f : V → ℕ) (d R : ℕ) (p q C τ ε : ℝ) : Prop where
  height : Height G f
  center : f v ≤ d
  cost : sphereCost G f J d R ≤ τ
  comparison : ∃ I O : E → Prop, (∀ e, ¬ below G f d e → O e) ∧
    Pinned G J v c u I O p ε ∧ Pinned G J v a u I O q ε ∧
    ProductGap G J J J v v u u u (fun e => ¬ I e) O ε ∧
    pairInverse (remote G J v u u I) ≤ C

theorem mark_bound (hu : ∀ v, Row G J v u) (c a v : V)
    (hp : correlation G J (pair c v) ≤ p) (hq : correlation G J (pair a v) ≤ q)
    (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (B : Prop) (K : Set V) (f : V → ℕ) (hd : d ≤ R)
    (h : B → AtMark G J u c a v f d R p q C τ ε) :
    mark (switched G J u c v) (switched G J u a v) K ≤
      markWeight B q C * previous (switched G J u c v) K +
      errorAt B p q (C*τ+3*ε) f R K := by
  have r := hu v
  have hp₀ := (correlation_nonneg G J _ r.bonds).trans hp
  have hq₀ := (correlation_nonneg G J _ r.bonds).trans hq
  have h₁ : mark (switched G J u c v) (switched G J u a v) K ≤ p*q := by
    refine (switched_crude G J u u c a v K r.bonds r.nonneg r.nonneg).trans ?_
    exact mul_le_mul ((mul_le_of_le_one_right (correlation_nonneg _ _ _ r.bonds)
      r.mass).trans hp) ((mul_le_of_le_one_right (correlation_nonneg _ _ _ r.bonds)
      r.mass).trans hq) (mul_nonneg (correlation_nonneg _ _ _ r.bonds)
      (amount_nonneg _ _ _ _ _ r.bonds r.nonneg)) hp₀
  by_cases hB : B
  · rw [markWeight,if_pos hB,errorAt,if_pos hB]
    by_cases hf : ∀ y ∈ K, R ≤ f y
    · obtain ⟨hh,hv,hcost,I,O,ho,g,k,hs,hi⟩ := h hB
      refine (retained_bound r f K d R hh hv hd hf g k hs hε ho hC hi hcost).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (closeCount_nonneg _ _ _)) (mul_nonneg hp₀ hq₀))
    · have h₂ : 0 ≤ previous (switched G J u c v) K := sum_nonneg fun P _ =>
        mul_nonneg (switched_nonneg G J u c v r.bonds r.nonneg P) (flag_nonneg P K)
      refine h₁.trans (le_add_of_nonneg_of_le (by positivity) ?_)
      exact le_mul_of_one_le_right (mul_nonneg hp₀ hq₀)
        (le_add_of_nonneg_of_le (by positivity) (closeCount_one _ _ _ hf))
  · simpa only [markWeight,errorAt,if_neg hB,zero_mul,zero_add] using h₁

/-- Finite square estimate with every coefficient in ambient units. -/
theorem square_bound (hu : ∀ v, Row G J v u) (c a : V) (p q : V → ℝ)
    (hp : ∀ v, correlation G J (pair c v) ≤ p v)
    (hq : ∀ v, correlation G J (pair a v) ≤ q v)
    (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (B : V → Prop) (f : V → V → ℕ) (hd : d ≤ R)
    (h : ∀ v, B v → AtMark G J u c a v (f v) d R (p v) (q v) C τ ε)
    (he : ∀ v, B v → (∑ y with f v y < R, q y) ≤ η)
    {L M N : ℝ} (hL : 0 ≤ L)
    (hl : ∀ v, leaf G J (fun y => markWeight (B y) (q y) C) v ≤ L)
    (hM : (∑ v, if B v then p v*q v else 0) ≤ M)
    (hN : (∑ v, if ¬ B v then p v*q v else 0) ≤ N) :
    square (armLaw G J u c) (armLaw G J u a) ≤
      2*L^2 + 2*(M*(C*τ+3*ε+η) + N) := by
  let e (v : V) := errorAt (B v) (p v) (q v) (C*τ+3*ε) (f v) R
  have hp' (v) := (correlation_nonneg _ _ _ (hu a).bonds).trans (hp v)
  have hq' (v) := (correlation_nonneg _ _ _ (hu a).bonds).trans (hq v)
  have hg (v) : 0 ≤ markWeight (B v) (q v) C := by
    unfold markWeight
    split
    · exact mul_nonneg (hq' v) hC
    · exact le_rfl
  have hs := current_square G J u u (fun y => markWeight (B y) (q y) C) c a
    (hu a).bonds (hu a).nonneg (hu a).nonneg hg hL zero_le_one (fun v => (hu v).mass)
    (hl c) (fun v _ => hl v) e
    (fun v K => mark_bound hu c a v (hp v) (hq v) hC hτ hε (B v) K (f v) hd (h v))
  rw [mul_one] at hs
  refine hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  unfold errors
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hM (by positivity)) hN)
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun v _ => errorAt_sum hu a (f v) R q hq (B v) (hp' v)
    (hq' v) (by positivity) (he v)

end
end IsingCurrent.HitProduct
