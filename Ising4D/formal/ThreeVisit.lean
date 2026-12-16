import Ising4D.formal.Exposure
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Three marks on an Ising current component

On a finite ferromagnetic graph, put the same three marks in each of
two source sets. Parity in the component of the first terminal forces
either one mark or all three. The one-mark terms are the diagonal of a
product of two four-spin functions, with both remaining correlations
evaluated on the complement of the marked component. This gives a path
bound using only two-colour switches and exposure at fixed marks.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V] [Fintype V]

/-- Source set for an endpoint and three labelled marks, with repetitions. -/
def threeBoundary (x i j k : V) : Bits V := pair x i + pair j k

omit [Fintype E] [Fintype V] in
theorem threeBoundary_swap (x i j k : V) :
    threeBoundary x i j k = threeBoundary x j i k := by
  unfold threeBoundary pair
  ac_rfl

omit [Fintype E] [Fintype V] in
theorem threeBoundary_rotate (x i j k : V) :
    threeBoundary x i j k = threeBoundary x k i j := by
  unfold threeBoundary pair
  ac_rfl

omit [Fintype E] [Fintype V] in
theorem threeBoundary_total (x y i j k : V) :
    threeBoundary x i j k + threeBoundary y i j k = pair x y := by
  rw [threeBoundary, threeBoundary, add_add_add_comm, pair_comm y i, pair_chain]
  rw [← add_assoc, CurrentSwitch.add_cancel]

/-- The component of the first endpoint contains an odd number of marks
counted with multiplicity. -/
theorem three_mark_parity (G : Bonds E V) (n m : Counts E) (x i j k : V)
    (hn : G.boundary n = threeBoundary x i j k) :
    (Joined G (n+m) x i → (Joined G (n+m) x j ↔ Joined G (n+m) x k)) ∧
    (¬ Joined G (n+m) x i → (Joined G (n+m) x j ↔ ¬ Joined G (n+m) x k)) := by
  have hclosed : ClosedFor G n (fun _ => False) (Joined G (n+m) x) :=
    fun e he hi => component_closed G (n+m) x e (he.trans_le (Nat.le_add_right (n e) (m e))) hi
  have hz := even_on_closed G n _ hclosed
  rw [hn] at hz
  have hx : Joined G (n+m) x x := Joins.refl _ _ _ _
  simp only [threeBoundary, pair, Pi.add_apply, site, sum_add_distrib, sum_ite_eq',
    mem_filter, mem_univ, true_and, hx, if_true] at hz
  by_cases hi : Joined G (n+m) x i <;> by_cases hj : Joined G (n+m) x j <;>
    by_cases hk : Joined G (n+m) x k <;> simp [hi,hj,hk] at hz ⊢

omit [Fintype V] in
/-- At fixed component K containing i and y, switch the second
source y against that mark, keeping every count on the sum fixed. -/
theorem three_mark_switch (G : Bonds E V) (J : E → ℝ) (x y i j k : V) (K : Set V)
    (hi : i ∈ K) (hy : y ∈ K) :
    eventMass G J (threeBoundary x i j k) (threeBoundary y i j k)
         (fun N => cluster G N x = K) =
    eventMass G J (pair x y + pair j k) (pair j k)
         (fun N => cluster G N x = K) := by
  have sw := fixed_edge_switch G J J (fun _ => False) (threeBoundary x i j k)
    (threeBoundary y i j k) (pair i y) (fun N => cluster G N x = K)
    (fun _ _ => 1) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
    (fun N h => movable_of_joins G N _ i y (by
      have hxi : Joined G N x i := show i ∈ cluster G N x from h.symm ▸ hi
      have hxy : Joined G N x y := show y ∈ cluster G N x from h.symm ▸ hy
      exact hxi.symm.trans hxy))
  have hx : threeBoundary x i j k + pair i y = pair x y + pair j k := by
    rw [threeBoundary, add_right_comm, pair_chain]
  have hy' : threeBoundary y i j k + pair i y = pair j k := by
    rw [threeBoundary, add_right_comm, pair_chain, pair_self, zero_add]
  rw [hx, hy'] at sw
  exact sw

/-- Contribution at a fixed component if all the marks are on it. -/
theorem three_mark_all (G : Bonds E V) (J : E → ℝ) (x y i j k : V) (K : Set V)
    (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K) (hy : y ∈ K) :
    eventMass G J (threeBoundary x i j k) (threeBoundary y i j k)
         (fun N => cluster G N x = K) = clusterMass G J x y K := by
  rw [three_mark_switch G J x y i j k K hi hy, eventMass_pair,
    CurrentSwitch.add_cancel, clusterMass]
  refine eventMass_congr _ _ _ _ fun n m _ _ => ?_
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have hxj : Joined G (n+m) x j := show j ∈ cluster G (n+m) x from h.symm ▸ hj
  have hxk : Joined G (n+m) x k := show k ∈ cluster G (n+m) x from h.symm ▸ hk
  exact hxj.symm.trans hxk

/-- With a single mark on K, the other two are a pair in the complement.
The same residual correlation occurs once for each colour. -/
theorem three_mark_one (G : Bonds E V) (J : E → ℝ) (x y i j k : V) (K : Set V)
    (hi : i ∈ K) (hj : j ∉ K) (hy : y ∈ K) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (threeBoundary x i j k) (threeBoundary y i j k)
         (fun N => cluster G N x = K) =
    clusterMass G J x y K * remaining G J K j k ^ 2 := by
  have hxj (N) (h : cluster G N x = K) : ¬ Joined G N x j :=
    fun he => hj (h ▸ (show j ∈ cluster G N x from he))
  have h₂ : eventMass G J (pair x y + pair j k) 0 (fun N => cluster G N x = K) =
      clusterMass G J x y K * remaining G J K j k := by
    rw [clusterMass, ← eventMass_expose G J (pair x y) x j k hJ K, eventMass_pair]
    refine eventMass_congr _ _ _ _ fun n m hn hm => ?_
    have hN : G.boundary (n+m) = pair x y + pair j k := by
      rw [Bonds.boundary_add, hn, hm, add_zero]
    refine ⟨fun h => ⟨⟨h,hxj _ h⟩, ?_⟩, fun h => h.1.1⟩
    have hxy : Joined G (n+m) x y := show y ∈ cluster G (n+m) x from h.symm ▸ hy
    exact four_source_complement G _ x y j k hN hxy
  rw [three_mark_switch G J x y i j k K hi hy, sq, ← mul_assoc, ← h₂,
    ← eventMass_expose G J (pair x y + pair j k) x j k hJ K]
  exact eventMass_congr _ _ _ _ fun n m _ _ => ⟨fun h => ⟨h,hxj _ h⟩, And.left⟩

/-- The diagonal at i in the product of two four-spin functions. -/
def threeDiagonal (G : Bonds E V) (J : E → ℝ) (x y i j k : V) (K : Set V) : ℝ :=
  (if i ∈ K then clusterMass G J x y K else 0) * remaining G J K j k ^ 2

/-- Exact four-spin product decomposition at a fixed component. -/
theorem three_mark_decompose (G : Bonds E V) (J : E → ℝ) (x y i j k : V)
    (K : Set V) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (threeBoundary x i j k) (threeBoundary y i j k)
         (fun N => cluster G N x = K) =
    (if i ∈ K ∧ j ∈ K ∧ k ∈ K then clusterMass G J x y K else 0) +
      threeDiagonal G J x y i j k K +
      threeDiagonal G J x y j i k K + threeDiagonal G J x y k i j K := by
  by_cases hy : y ∈ K
  swap
  · have hw : clusterMass G J x y K = 0 := by
      by_contra h
      exact hy (clusterMass_support _ _ _ _ _ h).2
    have he : eventMass G J (threeBoundary x i j k) (threeBoundary y i j k)
         (fun N => cluster G N x = K) = 0 := by
      refine eventMass_zero _ _ _ _ fun n m hn hm h => ?_
      have hN : G.boundary (n+m) = pair x y := by
        rw [Bonds.boundary_add, hn, hm, threeBoundary_total]
      exact hy (h ▸ (show y ∈ cluster G (n+m) x from source_joined G _ x y hN))
    simp [he, threeDiagonal, hw]
  have hbad (hbad : ¬ ((i ∈ K → (j ∈ K ↔ k ∈ K)) ∧ (i ∉ K → (j ∈ K ↔ k ∉ K)))) :
      eventMass G J (threeBoundary x i j k) (threeBoundary y i j k)
         (fun N => cluster G N x = K) = 0 := by
    refine eventMass_zero _ _ _ _ fun n m hn _ h => ?_
    have he := three_mark_parity G n m x i j k hn
    change cluster G (n+m) x = K at h
    rw [← h] at hbad
    exact hbad he
  by_cases hi : i ∈ K <;> by_cases hj : j ∈ K <;> by_cases hk : k ∈ K
  · rw [three_mark_all G J x y i j k K hi hj hk hy]
    simp [threeDiagonal, hi, hj, hk, remaining_of_deleted G J K j k (Or.inl hj),
      remaining_of_deleted G J K i k (Or.inl hi), remaining_of_deleted G J K i j (Or.inl hi)]
  · rw [hbad (by simp [hi,hj,hk])]
    simp [threeDiagonal, hi, hj, hk, remaining_of_deleted G J K j k (Or.inl hj),
      remaining_of_deleted G J K i k (Or.inl hi)]
  · rw [hbad (by simp [hi,hj,hk])]
    simp [threeDiagonal, hi, hj, hk, remaining_of_deleted G J K j k (Or.inr hk),
      remaining_of_deleted G J K i j (Or.inl hi)]
  · rw [three_mark_one G J x y i j k K hi hj hy hJ]
    simp [threeDiagonal, hi, hj, hk]
  · rw [hbad (by simp [hi,hj,hk])]
    simp [threeDiagonal, hi, hj, hk, remaining_of_deleted G J K i k (Or.inr hk),
      remaining_of_deleted G J K i j (Or.inr hj)]
  · rw [threeBoundary_swap x i j k, threeBoundary_swap y i j k,
      three_mark_one G J x y j i k K hj hi hy hJ]
    simp [threeDiagonal, hi, hj, hk]
  · rw [threeBoundary_rotate x i j k, threeBoundary_rotate y i j k,
      three_mark_one G J x y k i j K hk hi hy hJ]
    simp [threeDiagonal, hi, hj, hk]
  · rw [hbad (by simp [hi,hj,hk])]
    simp [threeDiagonal, hi, hj, hk]

/-- The whole mass of a supplemented pair with three required visits. -/
def threeVisit (G : Bonds E V) (J : E → ℝ) (x y i j k : V) : ℝ :=
  ∑ K : Set V, if i ∈ K ∧ j ∈ K ∧ k ∈ K then clusterMass G J x y K else 0

theorem three_visit_identity (G : Bonds E V) (J : E → ℝ) (x y i j k : V)
    (hJ : ∀ e, 0 ≤ J e) :
    correlation G J (threeBoundary x i j k) * correlation G J (threeBoundary y i j k) =
      threeVisit G J x y i j k + ∑ K, threeDiagonal G J x y i j k K +
        ∑ K, threeDiagonal G J x y j i k K + ∑ K, threeDiagonal G J x y k i j K := by
  rw [← eventMass_true, eventMass_by_cluster _ _ _ _ x]
  simp only [and_true, three_mark_decompose G J x y i j k _ hJ, sum_add_distrib, threeVisit]

/-- The three products obtained by pairing x with one of the marks. -/
def threeLeg (G : Bonds E V) (J : E → ℝ) (x i j k : V) : ℝ :=
  correlation G J (pair x i) * correlation G J (pair j k)

def threePairSum (G : Bonds E V) (J : E → ℝ) (x i j k : V) : ℝ :=
  threeLeg G J x i j k + threeLeg G J x j i k + threeLeg G J x k i j

def threeDefect (G : Bonds E V) (J : E → ℝ) (x i j k : V) : ℝ :=
  threePairSum G J x i j k - correlation G J (threeBoundary x i j k)

theorem threeDefect_eq (G : Bonds E V) (J : E → ℝ) (x i j k : V)
    (hJ : ∀ e, 0 ≤ J e) :
    threeDefect G J x i j k = 2 * interaction G J x i j k := by
  rw [interaction_eq_cumulant _ _ _ _ _ _ hJ]
  unfold threeDefect threePairSum threeLeg threeBoundary fourthCumulant
  rw [pair_comm j i]
  ring

omit [Fintype V] in
theorem threeDefect_swap (G : Bonds E V) (J : E → ℝ) (x i j k : V) :
    threeDefect G J x i j k = threeDefect G J x j i k := by
  unfold threeDefect threePairSum threeLeg
  rw [threeBoundary_swap x i j k, pair_comm i j, add_comm
    (correlation G J (pair x i) * correlation G J (pair j k))]

omit [Fintype V] in
theorem threeDefect_rotate (G : Bonds E V) (J : E → ℝ) (x i j k : V) :
    threeDefect G J x i j k = threeDefect G J x k i j := by
  unfold threeDefect threePairSum threeLeg
  rw [threeBoundary_rotate x i j k, pair_comm k j, pair_comm k i]
  ring

theorem threeDefect_bounds (G : Bonds E V) (J : E → ℝ) (x i j k : V)
    (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ threeDefect G J x i j k ∧
      threeDefect G J x i j k ≤ 2 * threeLeg G J x i j k := by
  rw [threeDefect_eq _ _ _ _ _ _ hJ, threeLeg]
  constructor
  · exact mul_nonneg (by norm_num) (interaction_nonneg G J x i j k hJ)
  · linarith only [interaction_add_disconnection G J x i j k, disconnection_nonneg G J x i j k hJ]

/-- Expose the other component first. The product of two deletion
losses appears with a positive sign in this lower bound. -/
theorem marked_survival_lower (G : Bonds E V) (J : E → ℝ) (x y i j k : V)
    (hJ : ∀ e, 0 ≤ J e) :
    correlation G J (pair x i) * correlation G J (pair y i) * correlation G J (pair j k)
      - interaction G J x i j k * correlation G J (pair y i)
      - interaction G J y i j k * correlation G J (pair x i) ≤
    ∑ K : Set V, (if i ∈ K then clusterMass G J x y K else 0) * remaining G J K j k := by
  rw [marked_exchange _ _ _ _ _ _ _ hJ]
  have h (a : V) : interaction G J a i j k =
      correlation G J (pair j k) * correlation G J (pair a i) - disconnection G J j k a i := by
    rw [interaction_swap]
    exact eq_sub_of_add_eq (interaction_add_disconnection G J j k a i)
  calc
    _ = disconnection G J j k x i * correlation G J (pair y i)
        + disconnection G J j k y i * correlation G J (pair x i)
        - correlation G J (pair j k) * correlation G J (pair x i) * correlation G J (pair y i) := by
          rw [h x, h y]
          ring
    _ ≤ _ := by
      rw [disconnection_eq_sum G J j k x i hJ, disconnection_eq_sum G J j k y i hJ,
        ← clusterMass_sum G J j k hJ]
      simp_rw [Finset.sum_mul]
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun K _ => ?_
      rw [remaining_comm G J K i y]
      have hp := mul_nonneg (clusterMass_nonneg G J j k K hJ)
        (mul_nonneg (sub_nonneg.mpr (remaining_le G J K x i hJ))
          (sub_nonneg.mpr (remaining_le G J K y i hJ)))
      linarith only [hp]

/-- Even after discarding the product of two losses, Cauchy--Schwarz on
the once-surviving term absorbs half of a product of four-point defects.
Neither a positive partition ratio nor distinct endpoints are needed. -/
private theorem diagonal_estimate {d e a p D T : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (ha : d ≤ 2*a) (hp : e ≤ 2*p)
    (hD : 0 ≤ D) (hT : 2*(a*p) - (d*p + e*a) ≤ 2*T)
    (hC : T^2 ≤ a*p*D) :
    a*p - d*p - e*a + d*e/2 ≤ D := by
  by_cases h : 2*(a*p) ≤ d*p + e*a
  · linarith only [h,hD,mul_le_mul_of_nonneg_left hp hd,mul_le_mul_of_nonneg_right ha he]
  · have hprod : 0 < a*p := by
      have ha' : 0 ≤ a := by linarith only [hd,ha]
      have hp' : 0 ≤ p := by linarith only [he,hp]
      linarith only [h,mul_nonneg hd hp',mul_nonneg he ha']
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge h)) hT 2
    apply le_of_mul_le_mul_left _ hprod
    linarith only [hsq,hC,sq_nonneg (d*p-e*a),mul_nonneg hprod.le (mul_nonneg hd he)]

/-- Lower bound for each diagonal in the exact decomposition. -/
theorem three_diagonal_lower (G : Bonds E V) (J : E → ℝ) (x y i j k : V)
    (hJ : ∀ e, 0 ≤ J e) :
    threeLeg G J x i j k * threeLeg G J y i j k
     - threeDefect G J x i j k * threeLeg G J y i j k
     - threeDefect G J y i j k * threeLeg G J x i j k
     + threeDefect G J x i j k * threeDefect G J y i j k / 2 ≤
        ∑ K, threeDiagonal G J x y i j k K := by
  let f := fun K : Set V => if i ∈ K then clusterMass G J x y K else 0
  let g := correlation G J (pair j k)
  have hw (K) : 0 ≤ f K := by
    unfold f
    split
    · exact clusterMass_nonneg _ _ _ _ _ hJ
    · exact le_rfl
  have hD (K) : 0 ≤ threeDiagonal G J x y i j k K :=
    mul_nonneg (hw K) (sq_nonneg _)
  obtain ⟨hd,ha⟩ := threeDefect_bounds G J x i j k hJ
  obtain ⟨he,hp⟩ := threeDefect_bounds G J y i j k hJ
  refine diagonal_estimate (T := g * ∑ K, f K * remaining G J K j k)
    hd he ha hp (sum_nonneg (fun K _ => hD K)) ?_ ?_
  · have hg : 0 ≤ g := correlation_nonneg _ _ _ hJ
    have hl := mul_le_mul_of_nonneg_left (marked_survival_lower G J x y i j k hJ) hg
    rw [threeDefect_eq _ _ _ _ _ _ hJ, threeDefect_eq _ _ _ _ _ _ hJ]
    unfold threeLeg f g
    unfold g at hl
    linarith only [hl]
  · have hc := sum_sq_le_sum_mul_sum_of_sq_eq_mul (r := fun K => f K * remaining G J K j k)
      univ (fun K _ => hw K) (fun K _ => hD K) (fun K _ => by
        change _ = f K * (f K * remaining G J K j k ^ 2)
        ring)
    rw [mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left hc (sq_nonneg g)) (le_of_eq ?_)
    unfold f threeLeg g
    rw [clusterMass_visit G J x y i, pair_comm i y]
    ring

/-- A three-mark chain with terminal labels x and y. -/
def threePath (G : Bonds E V) (J : E → ℝ) (x y i j k : V) : ℝ :=
  correlation G J (pair x i) * correlation G J (pair i j) *
  correlation G J (pair j k) * correlation G J (pair k y)

/-- The diagonal estimates absorb both first-order terms and the
product of defects in the product of four-spin functions. -/
private theorem three_diagonal_cancel {d e a b c p q r m n l t : ℝ}
    (h : (a+b+c-d) * (p+q+r-e) = t+m+n+l)
    (hm : a*p - d*p - e*a + d*e/2 ≤ m) (hn : b*q - d*q - e*b + d*e/2 ≤ n)
    (hl : c*r - d*r - e*c + d*e/2 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e) :
    t ≤ a*q + a*r + b*p + b*r + c*p + c*q := by
  linarith only [h,hm,hn,hl,mul_nonneg hd he]

/-- Three required visits on a supplemented pair. This finite path estimate
does not need cumulant inequalities of order above four. -/
theorem three_visit_upper (G : Bonds E V) (J : E → ℝ) (x y i j k : V)
    (hJ : ∀ e, 0 ≤ J e) :
    threeVisit G J x y i j k ≤ (
      threePath G J x y i j k + threePath G J x y i k j +
      threePath G J x y j i k + threePath G J x y j k i +
      threePath G J x y k i j + threePath G J x y k j i) := by
  have hmult := three_visit_identity G J x y i j k hJ
  have hc (z : V) : correlation G J (threeBoundary z i j k) =
      threeLeg G J z i j k + threeLeg G J z j i k + threeLeg G J z k i j
         - threeDefect G J z i j k := by
    rw [threeDefect, threePairSum]
    ring
  rw [hc x, hc y] at hmult
  have ha := three_diagonal_lower G J x y i j k hJ
  have hb := three_diagonal_lower G J x y j i k hJ
  have hz := three_diagonal_lower G J x y k i j hJ
  rw [← threeDefect_swap G J x i j k, ← threeDefect_swap G J y i j k] at hb
  rw [← threeDefect_rotate G J x i j k, ← threeDefect_rotate G J y i j k] at hz
  have hd := (threeDefect_bounds G J x i j k hJ).1
  have he := (threeDefect_bounds G J y i j k hJ).1
  refine le_trans (three_diagonal_cancel hmult ha hb hz hd he) (le_of_eq ?_)
  unfold threeLeg threePath
  rw [pair_comm i y, pair_comm j y, pair_comm k y, pair_comm j i, pair_comm k j, pair_comm k i]
  ring

/-- The event version uses exactly the product weights of the two
currents, normalized by the squared sourceless partition function. -/
theorem three_visit (G : Bonds E V) (J : E → ℝ) (x y i j k : V)
    (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (pair x y) 0
       (fun N => Joined G N x i ∧ Joined G N x j ∧ Joined G N x k) ≤
      (
      threePath G J x y i j k + threePath G J x y i k j +
      threePath G J x y j i k + threePath G J x y j k i +
      threePath G J x y k i j + threePath G J x y k j i) := by
  refine le_trans (le_of_eq ?_) (three_visit_upper G J x y i j k hJ)
  exact clusterMass_test G J x y (fun K => i ∈ K ∧ j ∈ K ∧ k ∈ K)

end
end IsingCurrent
