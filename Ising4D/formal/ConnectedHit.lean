import Ising4D.formal.ClosedFactor
import Ising4D.formal.Interaction
import Ising4D.formal.Triple

/-!
# Joint deficit and connected hits of an arbitrary set

An exposed union of components meeting a prescribed set supplies a
stronger comparison than treating the two losses separately. The
product of the deficits is retained with its exact coefficient. The
two ordered exposures in the final sum both use the same original
terminal weights.
-/

namespace IsingCurrent.ConnectedHit

open Finset CurrentSwitch Ordered Triple Interaction
open scoped Classical
noncomputable section

variable {E V : Type*}

def cover (G : Bonds E V) (P : Set V) (N : Counts E) : Set V :=
  reachFrom G N (fun _ => False) P

theorem cover_closed (G : Bonds E V) (P : Set V) (N : Counts E) :
    ClosedFor G N (fun _ => False) (· ∈ cover G P N) :=
  reachFrom_closed G N _ P

theorem cover_exposed (G : Bonds E V) (P : Set V) :
    Exposed G (fun n m => cover G P (n+m)) :=
  reachFrom_exposed G (fun _ => False) id (fun _ _ => P) (fun _ _ _ _ => rfl)

theorem subset_cover (G : Bonds E V) (P : Set V) (N : Counts E) :
    P ⊆ cover G P N := fun u hu => ⟨u,hu,Joins.refl _ _ _ _⟩

theorem cover_iff (G : Bonds E V) (P : Set V) (N : Counts E) (a : V) :
    a ∈ cover G P N ↔ ¬Disjoint (cluster G N a) P := by
  rw [cluster_disjoint_iff, not_not]
  rfl

def flag (P K : Set V) : ℝ := if Disjoint K P then 0 else 1

variable [Fintype V]

/-- The three costs after subtracting the disjoint hits. The third
term samples B on the complement of K, without renormalisation. -/
def costs (A B : Kernel V) (p q : Set V → ℝ) (P : Set V) : ℝ :=
  (∑ K, A ∅ K * flag P K * (q ∅ - q K)) +
  (∑ L, B ∅ L * flag P L * (p ∅ - p L)) +
  ∑ K, ∑ L, A ∅ K * B K L * flag P K * flag P L

theorem cost_balance (A B : Kernel V) (p q : Set V → ℝ) (P : Set V)
    (hex : Exchange A B) (ha : ∀ K, ∑ L, A K L = p K) (hb : ∀ K, ∑ L, B K L = q K) :
    (∑ K, A ∅ K * flag P K) * q ∅ + (∑ L, B ∅ L * flag P L) * p ∅ =
    (∑ K, ∑ L, A ∅ K * B K L * (flag P K + flag P L - flag P K * flag P L)) +
      costs A B p q P := by
  have h1 : ∑ K, ∑ L, A ∅ K * B K L * flag P K =
      ∑ K, A ∅ K * flag P K * q K := by
    refine sum_congr rfl fun K _ => ?_
    rw [← hb, mul_sum]
    exact sum_congr rfl fun L _ => mul_right_comm _ _ _
  have h2 : ∑ K, ∑ L, A ∅ K * B K L * flag P L =
      ∑ L, B ∅ L * flag P L * p L := by
    rw [sum_comm]
    refine sum_congr rfl fun L _ => ?_
    rw [← ha, mul_sum]
    refine sum_congr rfl fun K _ => ?_
    have h := hex ∅ K L
    rw [Set.empty_union, Set.empty_union] at h
    rw [h, mul_right_comm]
  simp only [costs, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← mul_assoc]
  rw [h1, h2, sum_mul, sum_mul]
  ring

variable [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ)

def coverMass (P K : Set V) : ℝ :=
  eventMass G J 0 0 (fun N => cover G P N = K)

def anyHit (a x b y : V) (P : Set V) : ℝ :=
  eventMass G J (pair a x) (pair b y) (fun N => a ∈ cover G P N ∨ b ∈ cover G P N)

def connected (a x b y : V) (P : Set V) : ℝ :=
  eventMass G J (pair a x) (pair b y) (fun N =>
    (a ∈ cover G P N ∨ b ∈ cover G P N) ∧ Joined G N a b)

def disconnected (a x b y : V) (P : Set V) : ℝ :=
  eventMass G J (pair a x) (pair b y) (fun N =>
    (a ∈ cover G P N ∨ b ∈ cover G P N) ∧ ¬Joined G N a b)

theorem cover_total (P : Set V) (hJ : ∀ e, 0 ≤ J e) : ∑ K, coverMass G J P K = 1 := by
  simpa only [and_true, eventMass_true, correlation_zero G J hJ, mul_one, coverMass] using
    (eventMass_by_total G J 0 0 (cover G P) (fun _ => True)).symm

omit [Fintype V] in
theorem cover_support (P K : Set V) (h : coverMass G J P K ≠ 0) : P ⊆ K := by
  by_contra! h'
  obtain ⟨v,hp,hk⟩ := Set.not_subset.mp h'
  exact h (eventMass_zero _ _ _ _ fun n m _ _ he => hk (he ▸ subset_cover G P (n+m) hp))

theorem fixed_avoid (a x b y : V) (P K : Set V) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (pair a x) (pair b y) (fun N =>
      cover G P N = K ∧ Joined G N a b ∧ ¬(a ∈ cover G P N ∨ b ∈ cover G P N)) =
    coverMass G J P K * afterDeletion G J interaction K a x b y := by
  by_cases h : (a ∈ K ∨ x ∈ K) ∨ (b ∈ K ∨ y ∈ K)
  · rw [afterDeletion, if_pos h, mul_zero]
    refine eventMass_zero _ _ _ _ fun n m hn hm ht => ?_
    have hax := (source_joined G n a x hn).mono (show n ≤ n+m from le_self_add)
    have hby := (source_joined G m b y hm).mono (show m ≤ n+m from le_add_self)
    have hc := cover_closed G P (n+m)
    rw [← ht.1] at h
    apply ht.2.2
    rcases h with (ha|hx)|(hb|hy)
    · exact .inl ha
    · exact .inl ((hax _ hc).mpr hx)
    · exact .inr hb
    · exact .inr ((hby _ hc).mpr hy)
  obtain ⟨⟨ha,hx⟩,hb,hy⟩ := (show (a ∉ K ∧ x ∉ K) ∧ (b ∉ K ∧ y ∉ K) by
    simpa only [not_or] using h)
  have hs := closed_event_factor G J 0 (pair a x) 0 (pair b y) (cover G P) K
    (fun N => Joined G N a b) (cover_exposed G P) (cover_closed G P)
    (by rw [zero_add]; exact cut_misses_pair _ ha hx)
    (by rw [zero_add]; exact cut_misses_pair _ hb hy) hJ
  simp only [zero_add] at hs
  rw [afterDeletion, if_neg h]
  refine Eq.trans ?_ hs
  refine eventMass_congr _ _ _ _ fun n m _ _ => and_congr_right fun he => ?_
  have hc : ClosedFor G (n+m) (fun _ => False) (· ∈ K) := he ▸ cover_closed G P (n+m)
  have hi := Set.ext_iff.mp (cluster_off_closed G K (n+m) a hc ha) b
  simp only [mem_cluster] at hi
  simp only [he,ha,hb,or_self,not_false_eq_true,and_true,hi]

/-- The connected mass avoiding P is the mixture of the interactions
on the graphs left by the double sourceless cover of P. -/
theorem connected_avoid (a x b y : V) (P : Set V) (hJ : ∀ e, 0 ≤ J e) :
    interaction G J a x b y =
      connected G J a x b y P + integral (coverMass G J P)
        (fun K => afterDeletion G J interaction K a x b y) := by
  rw [interaction, eventMass_split G J _ _ _ (fun N => a ∈ cover G P N ∨ b ∈ cover G P N)]
  refine congrArg₂ (· + ·) (eventMass_congr _ _ _ _ fun _ _ _ _ => and_comm) ?_
  rw [eventMass_by_total G J _ _ (cover G P)]
  exact sum_congr rfl fun K _ => fixed_avoid G J a x b y P K hJ

def difference (a x : V) (K : Set V) : ℝ :=
  correlation G J (pair a x) - remaining G J K a x

theorem connected_loss (a x b y : V) (P : Set V) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ interaction G J a x b y - afterDeletion G J interaction P a x b y ∧
    interaction G J a x b y - afterDeletion G J interaction P a x b y ≤
      connected G J a x b y P := by
  constructor
  · have h := after_antitone G J a x b y hJ (Set.empty_subset P)
    simp only [after_empty] at h
    exact sub_nonneg.mpr h
  rw [connected_avoid G J a x b y P hJ]
  suffices h : integral (coverMass G J P) (fun K => afterDeletion G J interaction K a x b y)
      ≤ afterDeletion G J interaction P a x b y by linarith
  unfold integral
  calc
    _ ≤ ∑ K, coverMass G J P K * afterDeletion G J interaction P a x b y := by
      refine sum_le_sum fun K _ => ?_
      by_cases h : coverMass G J P K = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_left (after_antitone G J a x b y hJ
        (cover_support _ _ P K h)) (eventMass_nonneg _ _ _ _ _ hJ)
    _ = _ := by rw [← sum_mul, cover_total G J P hJ, one_mul]

def point (a x : V) : Kernel V := fun S => depletedMass G J S a x

def value (a x : V) (S : Set V) : ℝ := remaining G J S a x

theorem disconnected_hit (a x b y : V) (P : Set V) (hJ : ∀ e, 0 ≤ J e) :
    disconnected G J a x b y P =
      ∑ K, ∑ L, point G J a x ∅ K * point G J b y K L *
        (flag P K + flag P L - flag P K * flag P L) := by
  rw [disconnected, eventMass_by_cluster _ _ _ _ a]
  refine sum_congr rfl fun K _ => ?_
  rw [eventMass_by_cluster _ _ _ _ b]
  refine sum_congr rfl fun L _ => ?_
  have hu (N : Counts E) (ha : cluster G N a = K) (hb : cluster G N b = L) :
      (a ∈ cover G P N ∨ b ∈ cover G P N) ↔ ¬Disjoint K P ∨ ¬Disjoint L P := by
    rw [cover_iff, cover_iff, ha, hb]
  unfold point
  rw [depleted_empty]
  by_cases h : ¬Disjoint K P ∨ ¬Disjoint L P
  · have hf : flag P K + flag P L - flag P K * flag P L = 1 := by
      by_cases hk : Disjoint K P <;> by_cases hl : Disjoint L P <;> simp [flag,hk,hl] at h ⊢
    rw [hf, mul_one, ← disconnection_components G J a x b y K L hJ]
    refine eventMass_congr _ _ _ _ fun n m _ _ => ?_
    exact ⟨fun z => ⟨z.2.1,z.1,z.2.2.2⟩, fun z =>
      ⟨z.2.1,z.1,(hu _ z.1 z.2.1).mpr h,z.2.2⟩⟩
  · have hf : flag P K + flag P L - flag P K * flag P L = 0 := by
      simp only [not_or,not_not] at h
      simp [flag,h.1,h.2]
    rw [hf,mul_zero]
    exact eventMass_zero _ _ _ _ fun n m _ _ z => h ((hu _ z.2.1 z.1).mp z.2.2.1)

theorem single_hit (a x : V) (P : Set V) :
    eventMass G J (pair a x) 0 (fun N => a ∈ cover G P N) =
      ∑ K, point G J a x ∅ K * flag P K := by
  have h := clusterMass_test G J a x (fun K => ¬Disjoint K P)
  simp only [cover_iff]
  rw [h]
  refine sum_congr rfl fun K _ => ?_
  by_cases hk : Disjoint K P <;> simp [flag,point,depleted_empty,hk]

/-- The missing product is a *joint* mean on the cover. Both rows are
evaluated using the same exposed set of double sourceless components. -/
theorem union_with_product (a x b y : V) (P : Set V) (hJ : ∀ e, 0 ≤ J e) :
    anyHit G J a x b y P +
      integral (coverMass G J P) (fun K => difference G J a x K * difference G J b y K) =
    (∑ K, point G J a x ∅ K * flag P K) * value G J b y ∅ +
      (∑ L, point G J b y ∅ L * flag P L) * value G J a x ∅ := by
  have h := test_remote G J a x b y (cover G P) (fun _ => 1) hJ
    (cover_exposed G P) (cover_closed G P) (fun _ _ _ _ => rfl) (fun _ => le_of_eq abs_one)
  simp only [pairW_one,correlation_zero _ _ hJ,one_mul,mul_one] at h
  have hm := pairW_by_total G J 0 0 (cover G P)
    (fun K => difference G J a x K * difference G J b y K)
  unfold difference at hm
  rw [hm] at h
  rw [← single_hit, ← single_hit, eventMass_swap G J (pair b y), value, value,
    remaining_empty, remaining_empty]
  unfold anyHit eventMass integral coverMass
  simp only [eventMass,difference] at h ⊢
  linarith only [h]

theorem hit_balance (a x b y : V) (P : Set V) (hJ : ∀ e, 0 ≤ J e) :
    connected G J a x b y P +
      integral (coverMass G J P) (fun K => difference G J a x K * difference G J b y K) =
      costs (point G J a x) (point G J b y) (value G J a x) (value G J b y) P := by
  have h := union_with_product G J a x b y P hJ
  have hsplit : anyHit G J a x b y P =
      connected G J a x b y P + disconnected G J a x b y P :=
    eventMass_split G J (pair a x) (pair b y)
      (fun N => a ∈ cover G P N ∨ b ∈ cover G P N) (fun N => Joined G N a b)
  rw [hsplit, disconnected_hit _ _ _ _ _ _ _ hJ,
    cost_balance (point G J a x) (point G J b y) (value G J a x) (value G J b y) P (depleted_exchange G J hJ a x b y)
      (fun K => depleted_sum G J hJ K a x) (fun K => depleted_sum G J hJ K b y)] at h
  linarith only [h]

def encounter (a x b y : V) (S : Set V) : ℝ := afterDeletion G J interaction S a x b y

theorem joint_balance (a x b y : V) (P : Set V) (hJ : ∀ e, 0 ≤ J e) :
    integral (coverMass G J P) (jointError (value G J a x) (value G J b y) (encounter G J a x b y)) =
      costs (point G J a x) (point G J b y) (value G J a x) (value G J b y) P := by
  have h := connected_avoid G J a x b y P hJ
  rw [← hit_balance _ _ _ _ _ _ _ hJ]
  simp only [integral, jointError, value, encounter, difference, remaining_empty, after_empty,
    mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at h ⊢
  rw [← sum_mul, cover_total G J P hJ]
  linarith only [h]

theorem joint_le (a x b y : V) (P : Set V) (hJ : ∀ e, 0 ≤ J e) :
    connected G J a x b y P + difference G J a x P * difference G J b y P ≤
      costs (point G J a x) (point G J b y) (value G J a x) (value G J b y) P := by
  rw [← hit_balance _ _ _ _ _ _ _ hJ]
  refine add_le_add le_rfl ?_
  let c := difference G J a x P * difference G J b y P
  have h0 (z t : V) (K : Set V) : 0 ≤ difference G J z t K :=
    sub_nonneg.mpr (remaining_le G J K z t hJ)
  have hm (z t : V) (K : Set V) (h : P ⊆ K) :
      difference G J z t P ≤ difference G J z t K :=
    sub_le_sub_left (remaining_antitone G J z t hJ h) _
  calc
    _ = ∑ K, coverMass G J P K * c := by rw [← sum_mul, cover_total G J P hJ, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun K _ => ?_
      by_cases h : coverMass G J P K = 0
      · simp [h]
      have hsub := cover_support G J P K h
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hm a x K hsub) (hm b y K hsub) (h0 _ _ _) (h0 _ _ _))
        (eventMass_nonneg _ _ _ _ _ hJ)

section Weighted

def average (h k : V → ℝ) (F : V → V → ℝ) : ℝ := ∑ x, ∑ y, h x * k y * F x y

omit [Fintype E] [DecidableEq V] in
theorem average_add (h k : V → ℝ) (F H : V → V → ℝ) :
    average h k (fun x y => F x y + H x y) = average h k F + average h k H := by
  simp only [average, mul_add, sum_add_distrib]

omit [Fintype E] [DecidableEq V] in
theorem average_sub (h k : V → ℝ) (F H : V → V → ℝ) :
    average h k (fun x y => F x y - H x y) = average h k F - average h k H := by
  simp only [average, mul_sub, sum_sub_distrib]

omit [Fintype E] [DecidableEq V] in
theorem average_sum {α : Type*} [Fintype α] (h k : V → ℝ) (F : α → V → V → ℝ) :
    average h k (fun x y => ∑ j, F j x y) = ∑ j, average h k (F j) := by
  simp only [average, mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype E] [DecidableEq V] in
theorem average_mul (h k : V → ℝ) (f g : V → ℝ) :
    average h k (fun x y => f x * g y) = (∑ x, h x * f x) * ∑ y, k y * g y := by
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _

omit [Fintype E] [DecidableEq V] in
theorem average_le (h k : V → ℝ) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    {F H : V → V → ℝ} (hle : ∀ x y, F x y ≤ H x y) :
    average h k F ≤ average h k H :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hle x y) (mul_nonneg (hh x) (hk y))

def armLaw (h : V → ℝ) (a : V) : Kernel V := source (depletedMass G J) h a

def amount (h : V → ℝ) (a : V) (S : Set V) : ℝ := row (remaining G J) h a S

def encounters (h k : V → ℝ) (a b : V) (S : Set V) : ℝ :=
  pairSum (afterDeletion G J interaction S) h k a b

def jointDeficit (h k : V → ℝ) (a b : V) : Set V → ℝ :=
  jointError (amount G J h a) (amount G J k b) (encounters G J h k a b)

def encounterHit (h k : V → ℝ) (a b : V) (P : Set V) : ℝ :=
  average h k (fun x y => connected G J a x b y P)

def hitCosts (h k : V → ℝ) (a b : V) (P : Set V) : ℝ :=
  costs (armLaw G J h a) (armLaw G J k b) (amount G J h a) (amount G J k b) P

theorem cost_average (h k : V → ℝ) (a b : V) (P : Set V) :
    average h k (fun x y =>
      costs (point G J a x) (point G J b y) (value G J a x) (value G J b y) P) =
    hitCosts G J h k a b P := by
  unfold hitCosts costs
  rw [average_add, average_add, average_sum, average_sum, average_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun K _ => ?_
    rw [average_mul]
    simp only [armLaw, source, arm, amount, row, point, value, sum_mul, mul_sub, sum_sub_distrib,
      mul_assoc]
  · refine sum_congr rfl fun L _ => ?_
    simp_rw [mul_comm (_ * flag P L) (_ - _)]
    rw [average_mul]
    simp only [armLaw, source, arm, amount, row, point, value, sum_mul, mul_sub, sum_sub_distrib,
      mul_assoc]
  · refine sum_congr rfl fun K _ => ?_
    rw [average_sum]
    refine sum_congr rfl fun L _ => ?_
    unfold average armLaw source arm point
    simp only [sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring

theorem difference_average (h k : V → ℝ) (a b : V) (P : Set V) :
    average h k (fun x y => difference G J a x P * difference G J b y P) =
    (amount G J h a ∅ - amount G J h a P) * (amount G J k b ∅ - amount G J k b P) := by
  rw [average_mul]
  simp only [difference,amount,row,remaining_empty,mul_sub,sum_sub_distrib]

theorem deficit_average (h k : V → ℝ) (a b : V) (P : Set V) :
    average h k (fun x y =>
      jointError (value G J a x) (value G J b y) (encounter G J a x b y) P) =
    jointDeficit G J h k a b P := by
  unfold jointDeficit jointError
  rw [average_add, average_sub]
  simp only [value,remaining_empty]
  rw [show (fun x y =>
      (correlation G J (pair a x) - remaining G J P a x) *
      (correlation G J (pair b y) - remaining G J P b y)) =
        (fun x y => difference G J a x P * difference G J b y P) by rfl,
    difference_average]
  rfl

/-- Exact joint deficit after enlarging P to its cover. Each term in
hitCosts still has the terminal weights specified on the full graph. -/
theorem weighted_balance (h k : V → ℝ) (a b : V) (P : Set V) (hJ : ∀ e, 0 ≤ J e) :
    integral (coverMass G J P) (jointDeficit G J h k a b) = hitCosts G J h k a b P := by
  rw [← cost_average]
  simp_rw [← joint_balance G J _ _ _ _ P hJ]
  unfold integral
  rw [average_sum]
  refine sum_congr rfl fun K _ => ?_
  rw [← deficit_average]
  unfold average
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _

/-- An arbitrary smaller deletion rule inherits the same upper bound
because both nonnegative deficits and the interaction loss increase. -/
theorem deficit_mono (h k : V → ℝ) (a b : V) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    Monotone (jointDeficit G J h k a b) := by
  intro P T hPT
  have hp := row_antitone G J h a hJ hh
  have hq := row_antitone G J k b hJ hk
  have hi := weighted_antitone G J h k a b hJ hh hk
  exact add_le_add (mul_le_mul (sub_le_sub_left (hp hPT) _) (sub_le_sub_left (hq hPT) _)
    (sub_nonneg.mpr (hq (Set.empty_subset P))) (sub_nonneg.mpr (hp (Set.empty_subset T))))
    (sub_le_sub_left (hi hPT) _)

/-- The product of the deficits fits in the same three costs as the
connected hit. In particular this gives a joint estimate with no
separate product error and no conditional probability. -/
theorem weighted_hit (h k : V → ℝ) (a b : V) (P : Set V) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    let d := (amount G J h a ∅ - amount G J h a P) * (amount G J k b ∅ - amount G J k b P)
    0 ≤ jointDeficit G J h k a b P ∧
    jointDeficit G J h k a b P ≤ encounterHit G J h k a b P + d ∧
    encounterHit G J h k a b P + d ≤ hitCosts G J h k a b P := by
  have hm := deficit_mono G J h k a b hJ hh hk (Set.empty_subset P)
  have h0 : jointDeficit G J h k a b ∅ = 0 := by simp [jointDeficit, jointError]
  rw [h0] at hm
  refine ⟨hm,?_,?_⟩
  · rw [← deficit_average, ← difference_average, encounterHit, ← average_add]
    refine average_le h k hh hk fun x y => ?_
    simp only [jointError,value,encounter,difference,remaining_empty,after_empty]
    rw [add_comm]
    exact add_le_add (connected_loss G J a x b y P hJ).2 le_rfl
  · rw [← difference_average, encounterHit, ← average_add, ← cost_average]
    exact average_le h k hh hk fun x y => joint_le G J a x b y P hJ

theorem subset_bound (h k : V → ℝ) (a b : V) (P T : Set V) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) (hTP : T ⊆ P) :
    0 ≤ jointDeficit G J h k a b T ∧ jointDeficit G J h k a b T ≤ hitCosts G J h k a b P := by
  have hs := weighted_hit G J h k a b P hJ hh hk
  exact ⟨(weighted_hit G J h k a b T hJ hh hk).1,
    (deficit_mono G J h k a b hJ hh hk hTP).trans (hs.2.1.trans hs.2.2)⟩

end Weighted

end
end IsingCurrent.ConnectedHit
