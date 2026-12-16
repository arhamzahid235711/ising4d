import Ising4D.formal.Ordered
import Ising4D.formal.OutsideSource
import Ising4D.formal.Response
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A direct two-current derivative of the fourth cumulant

Six labelled spin insertions arise from differentiating one bond. On
their total current, a parity identity isolates a specified pair in a
component. A switch off that component yields an exact nonnegative
derivative of the encounter. The proof includes repeated sites and
zero couplings.
-/

namespace IsingCurrent.Interaction

open Finset CurrentSwitch Ordered
open scoped Classical
noncomputable section

variable {E V : Type*}

/-- The component at p contains precisely p and s among the six marks. -/
def separate (K : Set V) (p s t x b y : V) : Prop :=
  p ∈ K ∧ s ∈ K ∧ t ∉ K ∧ x ∉ K ∧ b ∉ K ∧ y ∉ K

def hit (P : Prop) : ℝ := if P then 1 else 0

def contribution (G : Bonds E V) (N : Counts E) (p s t x b y : V) : ℝ :=
  let P := separate (cluster G N p) p s t x b y
  hit P + hit (P ∧ Joined G N t x) + hit (P ∧ Joined G N t b) + hit (P ∧ Joined G N t y)

variable [Fintype E] [Fintype V] [DecidableEq V]

theorem last_pair (G : Bonds E V) (N : Counts E) (p s t x b y : V)
    (hN : G.boundary N = pair p s + pair t x + pair b y)
    (hs : Joined G N p s) (hx : Joined G N t x) : Joined G N b y := by
  have h := even_on_closed G N _ (component_closed G N b)
  rw [hN] at h
  have hbs : Joined G N b s ↔ Joined G N b p :=
    ⟨fun z => z.trans hs.symm, fun z => z.trans hs⟩
  have hbx : Joined G N b x ↔ Joined G N b t :=
    ⟨fun z => z.trans hx.symm, fun z => z.trans hx⟩
  have hbb : Joined G N b b := Joins.refl _ _ _ _
  simp only [pair, Pi.add_apply, site, sum_add_distrib, sum_ite_eq', mem_filter,
    mem_univ, true_and, hbs, hbx, hbb, if_true] at h
  by_contra hy
  by_cases hp : Joined G N b p <;> by_cases ht : Joined G N b t <;>
    simp [hp,ht,hy] at h

theorem swap_pair (G : Bonds E V) (N : Counts E) (p s t x b y : V)
    (hN : G.boundary N = pair p s + pair t x + pair b y)
    (hs : Joined G N p s) : Joined G N t x ↔ Joined G N b y := by
  exact ⟨last_pair _ _ _ _ _ _ _ _ hN hs,
    last_pair G N p s b y t x (by rw [hN]; ac_rfl) hs⟩

/-- Pointwise version of eq:sixmarks. Every occurrence is counted even
when two of the vertices coincide and cancel in the boundary. -/
theorem six_marks (G : Bonds E V) (N : Counts E) (p x b y u v : V)
    (hN : G.boundary N = pair p x + pair b y + pair u v) :
    hit True + hit (Joined G N b y) + hit (Joined G N x y) + hit (Joined G N b x) =
      hit (Joined G N u v) + hit (Joined G N p x) + hit (Joined G N p b) +
      hit (Joined G N p y) + contribution G N p u v x b y + contribution G N p v u x b y := by
  have hpp : Joined G N p p := Joins.refl _ _ _ _
  by_cases hx : Joined G N p x
  · have a := swap_pair G N p x b y u v hN hx
    have c : Joined G N x y ↔ Joined G N p y :=
      ⟨fun h => hx.trans h, fun h => hx.symm.trans h⟩
    have d : Joined G N b x ↔ Joined G N p b :=
      ⟨fun h => hx.trans h.symm, fun h => h.symm.trans hx⟩
    simp [contribution, hit, separate, mem_cluster, hx, a, c, d]
    ring
  by_cases hb : Joined G N p b
  · have a := swap_pair G N p b x y u v (by rw [hN]; unfold pair; ac_rfl) hb
    have c : Joined G N b y ↔ Joined G N p y :=
      ⟨fun h => hb.trans h, fun h => hb.symm.trans h⟩
    have d : Joined G N b x ↔ Joined G N p x :=
      ⟨fun h => hb.trans h, fun h => hb.symm.trans h⟩
    simp [contribution, hit, separate, mem_cluster, hb, a, c, d, hx]
    ring
  by_cases hy : Joined G N p y
  · have a := swap_pair G N p y b x u v (by rw [hN]; unfold pair; ac_rfl) hy
    have c : Joined G N b y ↔ Joined G N p b :=
      ⟨fun h => hy.trans h.symm, fun h => h.symm.trans hy⟩
    have d : Joined G N x y ↔ Joined G N p x :=
      ⟨fun h => hy.trans h.symm, fun h => h.symm.trans hy⟩
    simp [contribution, hit, separate, mem_cluster, hy, a, c, d, hx, hb]
    ring
  have h := even_on_closed G N _ (component_closed G N p)
  rw [hN] at h
  simp only [pair, Pi.add_apply, site, sum_add_distrib, sum_ite_eq', mem_filter,
    mem_univ, true_and, hpp, if_true, if_neg hx, if_neg hb, if_neg hy] at h
  by_cases hu : Joined G N p u
  · have hv : ¬Joined G N p v := by intro hv; simp [hu,hv] at h
    have huv : ¬Joined G N u v := fun hv' => hv (hu.trans hv')
    have a := swap_pair G N p u b y v x (by rw [hN]; unfold pair; ac_rfl) hu
    have c := swap_pair G N p u x y v b (by rw [hN]; unfold pair; ac_rfl) hu
    have d := swap_pair G N p u b x v y (by rw [hN]; unfold pair; ac_rfl) hu
    simp [contribution, hit, separate, mem_cluster, hpp, hu, hv, huv, hx, hb, hy, a, c, d]
  · have hv : Joined G N p v := by by_contra hv; simp [hu,hv] at h
    have huv : ¬Joined G N u v := fun hu' => hu (hv.trans hu'.symm)
    have a := swap_pair G N p v b y u x (by rw [hN]; unfold pair; ac_rfl) hv
    have c := swap_pair G N p v x y u b (by rw [hN]; unfold pair; ac_rfl) hv
    have d := swap_pair G N p v b x u y (by rw [hN]; unfold pair; ac_rfl) hv
    simp [contribution, hit, separate, mem_cluster, hpp, hu, hv, huv, hx, hb, hy, a, c, d]

section Mass

variable (G : Bonds E V) (J : E → ℝ)

/-- Sum of four unnormalised event masses. -/
def four (A : Bits V) (P Q R S : Counts E → Prop) : ℝ :=
  eventMass G J A 0 P + eventMass G J A 0 Q + eventMass G J A 0 R + eventMass G J A 0 S

omit [Fintype V] in
theorem four_eq (A : Bits V) (P Q R S : Counts E → Prop) :
    four G J A P Q R S = pairW G J J A 0 (fun n m =>
      hit (P (n+m)) + hit (Q (n+m)) + hit (R (n+m)) + hit (S (n+m))) := by
  have hb (U : Counts E → Prop) (n m) : |hit (U (n+m))| ≤ 1 := onTotal_one_bound _ n m
  have h2 (n m) : |hit (P (n+m)) + hit (Q (n+m))| ≤ 1 + 1 :=
    (abs_add_le _ _).trans (add_le_add (hb P n m) (hb Q n m))
  have h3 (n m) : |hit (P (n+m)) + hit (Q (n+m)) + hit (R (n+m))| ≤ 1 + 1 + 1 :=
    (abs_add_le _ _).trans (add_le_add (h2 n m) (hb R n m))
  rw [pairW_add _ _ _ _ _ _ _ h3 (hb S), pairW_add _ _ _ _ _ _ _ h2 (hb R),
    pairW_add _ _ _ _ _ _ _ (hb P) (hb Q)]
  rfl

omit [Fintype E] [Fintype V] in
private theorem four_bound (P Q R S : Counts E → Prop) (n m) :
    |hit (P (n+m)) + hit (Q (n+m)) + hit (R (n+m)) + hit (S (n+m))| ≤ 1 + 1 + 1 + 1 := by
  have hb (U : Counts E → Prop) : |hit (U (n+m))| ≤ 1 := onTotal_one_bound U n m
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hb P) (hb Q))) (hb R))) (hb S))

def separatedSum (A : Bits V) (p s t x b y : V) : ℝ :=
  let P := fun N => separate (cluster G N p) p s t x b y
  four G J A P (fun N => P N ∧ Joined G N t x) (fun N => P N ∧ Joined G N t b)
    (fun N => P N ∧ Joined G N t y)

theorem integrate_six (p x b y u v : V) (A : Bits V)
    (hA : A = pair p x + pair b y + pair u v) :
    four G J A (fun _ => True) (fun N => Joined G N b y)
      (fun N => Joined G N x y) (fun N => Joined G N b x) =
    four G J A (fun N => Joined G N u v) (fun N => Joined G N p x)
      (fun N => Joined G N p b) (fun N => Joined G N p y) +
      separatedSum G J A p u v x b y + separatedSum G J A p v u x b y := by
  have hadd (P Q R S P' Q' R' S' : Counts E → Prop) := fun n m =>
    (abs_add_le _ _).trans (add_le_add (four_bound P Q R S n m) (four_bound P' Q' R' S' n m))
  let P (s t : V) (N) := separate (cluster G N p) p s t x b y
  let q (s t j : V) (N) := P s t N ∧ Joined G N t j
  let f (a b : V) (N) := Joined G N a b
  have h1 := four_bound (f u v) (f p x) (f p b) (f p y)
  have h2 (s t : V) := four_bound (P s t) (q s t x) (q s t b) (q s t y)
  have h12 := hadd (f u v) (f p x) (f p b) (f p y) (P u v) (q u v x) (q u v b) (q u v y)
  simp only [separatedSum, four_eq]
  rw [← pairW_add _ _ _ _ _ _ _ h1 (h2 u v), ← pairW_add _ _ _ _ _ _ _ h12 (h2 v u)]
  refine pairW_congr_sources _ _ _ _ _ fun n m hn hm => ?_
  exact six_marks G (n+m) p x b y u v (by rw [Bonds.boundary_add, hn, hm, add_zero, hA])

theorem pair_product (A B : Bits V) (a b : V) (hA : A = B + pair a b) :
    eventMass G J A 0 (fun N => Joined G N a b) =
      correlation G J B * correlation G J (pair a b) := by
  rw [hA, ← eventMass_true, eventMass_pair]
  simp

def residual (p x b y u v : V) : ℝ :=
  let f := correlation G J
  let U := pair u v
  f (pair p x + pair b y + U) - f (pair p x + pair b y) * f U +
    f (pair p x + U) * f (pair b y) + f (pair p b + U) * f (pair x y) +
    f (pair p y + U) * f (pair b x) -
    f (pair b y + U) * f (pair p x) - f (pair x y + U) * f (pair p b) -
    f (pair b x + U) * f (pair p y)

theorem residual_eq (p x b y u v : V) (hJ : ∀ e, 0 ≤ J e) :
    let A := pair p x + pair b y + pair u v
    residual G J p x b y u v =
      separatedSum G J A p u v x b y + separatedSum G J A p v u x b y := by
  let A := pair p x + pair b y + pair u v
  have h := integrate_six G J p x b y u v A rfl
  unfold four at h
  rw [eventMass_true, correlation_zero G J hJ, mul_one,
    pair_product G J A (pair p x + pair u v) b y (by unfold A; ac_rfl),
    pair_product G J A (pair p b + pair u v) x y (by unfold A pair; ac_rfl),
    pair_product G J A (pair p y + pair u v) b x (by unfold A pair; ac_rfl),
    pair_product G J A (pair p x + pair b y) u v rfl,
    pair_product G J A (pair b y + pair u v) p x (by unfold A; ac_rfl),
    pair_product G J A (pair x y + pair u v) p b (by unfold A pair; ac_rfl),
    pair_product G J A (pair b x + pair u v) p y (by unfold A pair; ac_rfl)] at h
  dsimp only [residual, A] at h ⊢
  linarith only [h]

end Mass

section Exposure

variable (G : Bonds E V) (J : E → ℝ)

theorem restrict_four (A : Bits V) (p : V) (P Q R S : Counts E → Prop) :
    four G J A P Q R S = ∑ K,
      four G J A (fun N => cluster G N p = K ∧ P N) (fun N => cluster G N p = K ∧ Q N)
        (fun N => cluster G N p = K ∧ R N) (fun N => cluster G N p = K ∧ S N) := by
  unfold four
  rw [eventMass_by_cluster G J A 0 p P, eventMass_by_cluster G J A 0 p Q,
    eventMass_by_cluster G J A 0 p R, eventMass_by_cluster G J A 0 p S]
  simp only [sum_add_distrib]

/-- Switch one pair off the exposed component. Its two endpoints are
required to survive, even when they coincide. -/
theorem outside_pair (p s t x b y : V) (K : Set V) (A : Bits V)
    (hA : A = pair p s + pair b y + pair t x)
    (hp : p ∈ K) (hs : s ∈ K) (ht : t ∉ K) (hx : x ∉ K) (hb : b ∉ K) (hy : y ∉ K)
    (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J A 0 (fun N => cluster G N p = K ∧ Joined G N t x) =
      clusterMass G J p s K * correlation G (eraseSites G K J) (pair t x) *
        correlation G (eraseSites G K J) (pair b y) := by
  have h := eventMass_expose G J (pair p s + pair b y) p t x hJ K
  rw [eventMass_pair, eventMass_outside G J p s K (pair b y) hp hs
    (cut_misses_pair (· ∈ K) hb hy) hJ, remaining, if_neg (not_or.mpr ⟨ht,hx⟩),
    mul_right_comm] at h
  rw [hA]
  refine Eq.trans ?_ h
  refine eventMass_congr _ _ _ _ fun n m _ _ => ?_
  exact ⟨fun a => ⟨⟨a.1, fun h' => ht (a.1 ▸ (mem_cluster _ _ _ _).mpr h')⟩,a.2⟩,
    fun a => ⟨a.1.1,a.2⟩⟩

/-- The residual contribution after removing a component K. -/
def outside (K : Set V) (t x b y : V) : ℝ :=
  let R := remaining G J K
  2 * (R t x * R b y + R t b * R x y + R t y * R b x -
    afterDeletion G J interaction K t x b y)

omit [Fintype V] in
theorem outside_absent (K : Set V) (t x b y : V)
    (h : (t ∈ K ∨ x ∈ K) ∨ (b ∈ K ∨ y ∈ K)) : outside G J K t x b y = 0 := by
  rcases h with (h|h)|(h|h) <;> simp [outside, afterDeletion, remaining, h]

theorem outside_present (K : Set V) (t x b y : V)
    (ht : t ∉ K) (hx : x ∉ K) (hb : b ∉ K) (hy : y ∉ K)
    (hJ : ∀ e, 0 ≤ J e) :
    let g := correlation G (eraseSites G K J)
    outside G J K t x b y = g (pair t x + pair b y) +
      g (pair t x) * g (pair b y) + g (pair t b) * g (pair x y) + g (pair t y) * g (pair b x) := by
  simp only [outside, remaining, afterDeletion, ht, hx, hb, hy, or_self, if_false,
    interaction_eq_cumulant G _ t x b y (eraseSites_nonneg G K J hJ), fourthCumulant]
  ring

omit [Fintype V] in
theorem separate_restrict (A : Bits V) (p s t x b y : V) (K : Set V)
    (hK : separate K p s t x b y) (j : V) :
    eventMass G J A 0 (fun N => cluster G N p = K ∧
      separate (cluster G N p) p s t x b y ∧ Joined G N t j) =
    eventMass G J A 0 (fun N => cluster G N p = K ∧ Joined G N t j) := by
  exact eventMass_congr _ _ _ _ fun n m _ _ =>
    ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, h.1.symm ▸ hK, h.2⟩⟩

/-- The outside source sum and the three switched pair products on
the very same induced complement. -/
theorem separated_sum (p s t x b y : V) (A : Bits V)
    (hA : A = pair p s + (pair t x + pair b y)) (hJ : ∀ e, 0 ≤ J e) :
    separatedSum G J A p s t x b y =
      ∑ K, clusterMass G J p s K * outside G J K t x b y := by
  unfold separatedSum
  dsimp only
  rw [restrict_four G J A p]
  refine sum_congr rfl fun K _ => ?_
  unfold four
  by_cases hK : separate K p s t x b y
  · obtain ⟨hp,hs,ht,hx,hb,hy⟩ := hK
    have hK : separate K p s t x b y := ⟨hp,hs,ht,hx,hb,hy⟩
    have h0 : eventMass G J A 0 (fun N => cluster G N p = K ∧
          separate (cluster G N p) p s t x b y) =
        eventMass G J A 0 (fun N => cluster G N p = K) :=
      eventMass_congr _ _ _ _ fun n m _ _ =>
        ⟨And.left, fun h => ⟨h, h.symm ▸ hK⟩⟩
    have hB : cut (· ∈ K) (pair t x + pair b y) = 0 := by
      rw [show cut (· ∈ K) (pair t x + pair b y) =
            cut (· ∈ K) (pair t x) + cut (· ∈ K) (pair b y) by
          funext v; by_cases hv : v ∈ K <;> simp [cut,hv],
        cut_misses_pair (· ∈ K) ht hx, cut_misses_pair (· ∈ K) hb hy, add_zero]
    have h1 := eventMass_outside G J p s K _ hp hs hB hJ
    rw [← hA] at h1
    rw [h0, h1, separate_restrict G J A p s t x b y K hK x,
      separate_restrict G J A p s t x b y K hK b, separate_restrict G J A p s t x b y K hK y,
      outside_pair G J p s t x b y K A (by rw [hA]; ac_rfl) hp hs ht hx hb hy hJ,
      outside_pair G J p s t b x y K A (by rw [hA]; unfold pair; ac_rfl) hp hs ht hb hx hy hJ,
      outside_pair G J p s t y b x K A (by rw [hA]; unfold pair; ac_rfl) hp hs ht hy hb hx hJ,
      outside_present G J K t x b y ht hx hb hy hJ]
    ring
  · have h0 : eventMass G J A 0 (fun N => cluster G N p = K ∧
          separate (cluster G N p) p s t x b y) = 0 :=
      eventMass_zero _ _ _ _ fun n m _ _ h => hK (h.1 ▸ h.2)
    have h1 (j : V) : eventMass G J A 0 (fun N => cluster G N p = K ∧
          separate (cluster G N p) p s t x b y ∧ Joined G N t j) = 0 :=
      eventMass_zero _ _ _ _ fun n m _ _ h => hK (h.1 ▸ h.2.1)
    rw [h0, h1, h1, h1, zero_add, zero_add, zero_add]
    by_cases hm : clusterMass G J p s K = 0
    · rw [hm, zero_mul]
    obtain ⟨hp,hs⟩ := clusterMass_support G J p s K hm
    have hdel : (t ∈ K ∨ x ∈ K) ∨ (b ∈ K ∨ y ∈ K) := by
      by_contra h
      simp only [not_or] at h
      exact hK ⟨hp,hs,h.1.1,h.1.2,h.2.1,h.2.2⟩
    rw [outside_absent G J K t x b y hdel, mul_zero]

end Exposure

section Coefficient

variable (G : Bonds E V) (J : E → ℝ)

/-- Change of a spin product on increasing a single bond. -/
def increment (A : Bits V) (u v : V) : ℝ :=
  correlation G J (A + pair u v) - correlation G J A * correlation G J (pair u v)

/-- Coefficient of one bond in the product rule for −U₄/2. -/
def coefficient (p x b y u v : V) : ℝ :=
  let f := correlation G J
  let d := fun A => increment G J A u v
  (-(1/2)) * (d (pair p x + pair b y) -
    (d (pair p x) * f (pair b y) + f (pair p x) * d (pair b y)) -
    (d (pair p b) * f (pair x y) + f (pair p b) * d (pair x y)) -
    (d (pair p y) * f (pair b x) + f (pair p y) * d (pair b x)))

/-- One assignment in eq:iderv. Each summand is nonnegative at
ferromagnetic couplings. -/
def side (p s t x b y : V) : ℝ :=
  ∑ K, clusterMass G J p s K * (afterDeletion G J interaction K t x b y +
    remaining G J K t x * (correlation G J (pair b y) - remaining G J K b y) +
    remaining G J K t b * (correlation G J (pair x y) - remaining G J K x y) +
    remaining G J K t y * (correlation G J (pair b x) - remaining G J K b x))

theorem side_nonneg (p s t x b y : V) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ side G J p s t x b y := by
  refine sum_nonneg fun K _ => mul_nonneg (clusterMass_nonneg G J p s K hJ) ?_
  have h (j k l) : 0 ≤ remaining G J K t j *
      (correlation G J (pair k l) - remaining G J K k l) :=
    mul_nonneg (remaining_nonneg _ _ _ _ _ hJ) (sub_nonneg.mpr (remaining_le _ _ _ _ _ hJ))
  have hI : 0 ≤ afterDeletion G J interaction K t x b y := by
    unfold afterDeletion
    split
    · exact le_rfl
    · exact interaction_nonneg _ _ _ _ _ _ (eraseSites_nonneg _ _ _ hJ)
  exact add_nonneg (add_nonneg (add_nonneg hI (h x b y)) (h b x y)) (h y b x)

theorem reverse_second (p s t j : V) :
    disconnection G J p s t j = disconnection G J p s j t := by
  have h := interaction_add_disconnection G J p s t j
  rw [interaction_swap, interaction_reverse, interaction_swap, pair_comm t j] at h
  exact add_left_cancel (h.trans (interaction_add_disconnection G J p s j t).symm)

theorem increment_pair (p j u v : V) (hJ : ∀ e, 0 ≤ J e) :
    increment G J (pair p j) u v = disconnection G J p u v j + disconnection G J p v u j := by
  rw [increment, add_comm, mul_comm, bond_rule G J u v p j hJ,
    reverse_second G J p u j v, reverse_second G J p v j u]

def first (p s t x b y : V) : ℝ :=
  disconnection G J p s t x * correlation G J (pair b y) +
  disconnection G J p s t b * correlation G J (pair x y) +
  disconnection G J p s t y * correlation G J (pair b x)

theorem first_eq (p s t x b y : V) (A : Bits V)
    (hA : A = pair p s + (pair t x + pair b y)) (hJ : ∀ e, 0 ≤ J e) :
    first G J p s t x b y - 1/2 * separatedSum G J A p s t x b y = side G J p s t x b y := by
  rw [first, separated_sum G J p s t x b y A hA hJ,
    disconnection_eq_sum G J p s t x hJ, disconnection_eq_sum G J p s t b hJ,
    disconnection_eq_sum G J p s t y hJ]
  simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun K _ => ?_
  unfold outside
  ring

theorem coefficient_eq (p x b y u v : V) (hJ : ∀ e, 0 ≤ J e) :
    coefficient G J p x b y u v = side G J p u v x b y + side G J p v u x b y := by
  have h : coefficient G J p x b y u v =
    increment G J (pair p x) u v * correlation G J (pair b y) +
    increment G J (pair p b) u v * correlation G J (pair x y) +
    increment G J (pair p y) u v * correlation G J (pair b x) -
    1/2 * residual G J p x b y u v := by
      unfold coefficient residual increment
      ring
  let A := pair p x + pair b y + pair u v
  rw [h, increment_pair G J p x u v hJ, increment_pair G J p b u v hJ,
    increment_pair G J p y u v hJ, residual_eq G J p x b y u v hJ,
    ← first_eq G J p u v x b y A (by unfold A pair; ac_rfl) hJ,
    ← first_eq G J p v u x b y A (by unfold A pair; ac_rfl) hJ]
  unfold first A
  ring

theorem coefficient_nonneg (p x b y u v : V) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ coefficient G J p x b y u v := by
  rw [coefficient_eq _ _ _ _ _ _ _ _ hJ]
  exact add_nonneg (side_nonneg _ _ _ _ _ _ _ _ hJ) (side_nonneg _ _ _ _ _ _ _ _ hJ)

end Coefficient

section Derivative

variable (G : Bonds E V)

/-- The cumulant identity also holds as an algebraic identity at
signed bond strengths. This permits two-sided differentiation at a
zero coupling. Only the normalisation needs a new argument here. -/
theorem interaction_signed (J : E → ℝ) (a x b y : V) :
    interaction G J a x b y = -(1/2) * fourthCumulant G J a x b y := by
  have h0 : correlation G J 0 = 1 := by
    rw [correlation_eq_spinSum, spinSum_zero, div_self (spinPartition_pos G J).ne']
  have h : correlation G J (pair x y + pair a b) -
      correlation G J (pair x y) * correlation G J (pair a b) =
      disconnection G J a x b y + disconnection G J a y b x := by
    let A := pair x y + pair a b
    let P := fun N => ¬Joined G N a b
    have ht := eventMass_compl G J A 0 (fun N => Joined G N a b)
    rw [h0, mul_one] at ht
    rw [← pair_product G J A (pair x y) a b rfl, ← ht, add_sub_cancel_left,
      eventMass_split G J A 0 P (fun N => Joined G N b y),
      disconnection, disconnection, eventMass_pair, eventMass_pair, pair_four a x b y,
      pair_four a y b x, pair_comm y x]
    congr 1
    refine eventMass_congr _ _ _ _ fun n m hn hm => ?_
    have hp := four_component G (n+m) x y a b (by rw [Bonds.boundary_add, hn, hm, add_zero])
    exact and_congr_right fun h => (hp.2 h).symm
  unfold fourthCumulant
  rw [pair_four, mul_comm (correlation G J (pair a b))]
  linarith only [h, interaction_exchange G J a x b y,
    interaction_add_disconnection G J a x b y, interaction_add_disconnection G J a y b x]

theorem coefficient_hasDerivAt (J : ℝ → E → ℝ) (d : E → ℝ) (p x b y : V)
    (β : ℝ) (h : ∀ e, HasDerivAt (fun t => J t e) (d e) β) :
    HasDerivAt (fun t => interaction G (J t) p x b y)
      (∑ e, d e * coefficient G (J β) p x b y (G.left e) (G.right e)) β := by
  have H := correlation_hasDerivAt G J d β h
  have hv := (((H (pair p x + pair b y)).sub
    ((H (pair p x)).mul (H (pair b y)))).sub ((H (pair p b)).mul (H (pair x y)))).sub
      ((H (pair p y)).mul (H (pair b x)))
  rw [show (fun t => interaction G (J t) p x b y) =
      (fun t => -(1/2) * fourthCumulant G (J t) p x b y) from
    funext (fun t => interaction_signed G (J t) p x b y)]
  refine (hv.const_mul (-(1/2))).congr_deriv ?_
  simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold coefficient increment
  ring

/-- Equation iderv for a differentiable path of bond strengths. The
bond strengths at the point of differentiation can vanish. -/
theorem interaction_hasDerivAt (J : ℝ → E → ℝ) (d : E → ℝ) (p x b y : V)
    (β : ℝ) (h : ∀ e, HasDerivAt (fun t => J t e) (d e) β)
    (hβ : ∀ e, 0 ≤ J β e) :
    HasDerivAt (fun t => interaction G (J t) p x b y)
      (∑ e, d e * (side G (J β) p (G.left e) (G.right e) x b y +
        side G (J β) p (G.right e) (G.left e) x b y)) β := by
  refine (coefficient_hasDerivAt G J d p x b y β h).congr_deriv ?_
  exact sum_congr rfl fun e _ => congrArg (d e * ·) (coefficient_eq _ _ _ _ _ _ _ _ hβ)

/-- Entrywise monotonicity of the unnormalised interaction, including
all repeated labels. The analogous claim for disconnection is not used. -/
theorem interaction_mono (J L : E → ℝ) (p x b y : V) (hJ : ∀ e, 0 ≤ J e) (hJL : J ≤ L) :
    interaction G J p x b y ≤ interaction G L p x b y := by
  let d := L - J
  let B := fun r : ℝ => fun e => J e + r * d e
  let f := fun r => interaction G (B r) p x b y
  have hd (r : ℝ) (e : E) : HasDerivAt (fun t => B t e) (d e) r := by
    simpa only [B, one_mul] using ((hasDerivAt_id' r).mul_const (d e)).const_add (J e)
  have hh (r : ℝ) := coefficient_hasDerivAt G B d p x b y r (hd r)
  have hg (e : E) : 0 ≤ d e := sub_nonneg.mpr (hJL e)
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ => (hh r).continuousAt.continuousWithinAt)
      (fun r _ => (hh r).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    have hr' := interior_subset hr
    have hB (e : E) : 0 ≤ B r e := add_nonneg (hJ e) (mul_nonneg hr'.1 (hg e))
    unfold f
    rw [(hh r).deriv]
    exact sum_nonneg fun e _ => mul_nonneg (hg e)
      (coefficient_nonneg G (B r) p x b y (G.left e) (G.right e) hB)
  have hp := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hzero : B 0 = J := by funext e; simp [B]
  have hone : B 1 = L := by funext e; simp [B, d]
  simpa only [f,hzero,hone] using hp

omit [Fintype V] in
theorem after_nonneg (J : E → ℝ) (S : Set V) (p x b y : V) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ afterDeletion G J interaction S p x b y := by
  unfold afterDeletion
  split
  · exact le_rfl
  · exact interaction_nonneg _ _ _ _ _ _ (eraseSites_nonneg _ _ _ hJ)

theorem after_antitone (J : E → ℝ) (p x b y : V) (hJ : ∀ e, 0 ≤ J e) :
    Antitone (fun S => afterDeletion G J interaction S p x b y) := by
  intro S T hST
  change afterDeletion G J interaction T p x b y ≤ afterDeletion G J interaction S p x b y
  by_cases ht : (p ∈ T ∨ x ∈ T) ∨ (b ∈ T ∨ y ∈ T)
  · rw [afterDeletion, if_pos ht]
    exact after_nonneg G J S p x b y hJ
  have hs : ¬ ((p ∈ S ∨ x ∈ S) ∨ (b ∈ S ∨ y ∈ S)) :=
    fun h => ht (h.imp (Or.imp (fun h' => hST h') (fun h' => hST h'))
      (Or.imp (fun h' => hST h') (fun h' => hST h')))
  simp only [afterDeletion, if_neg ht, if_neg hs]
  refine interaction_mono G _ _ p x b y (eraseSites_nonneg _ _ _ hJ) ?_
  intro e
  by_cases h : incident G S e
  · have h' : incident G T e := h.imp (fun he => hST he) (fun he => hST he)
    simp [eraseSites, eraseBonds, replaceOn, h, h']
  · by_cases h' : incident G T e <;> simp [eraseSites, eraseBonds, replaceOn, h, h', hJ]

theorem weighted_antitone (J : E → ℝ) (k l : V → ℝ) (a b : V) (hJ : ∀ e, 0 ≤ J e)
    (hk : ∀ x, 0 ≤ k x) (hl : ∀ y, 0 ≤ l y) :
    Antitone (fun S => pairSum (afterDeletion G J interaction S) k l a b) := by
  intro S T hST
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (after_antitone G J a x b y hJ hST) (mul_nonneg (hk x) (hl y))

end Derivative

end
end IsingCurrent.Interaction
