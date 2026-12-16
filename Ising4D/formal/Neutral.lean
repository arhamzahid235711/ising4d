import Ising4D.formal.Peel
import Ising4D.formal.FirstExit

/-!
# Counting local components away from both source components

This file proves the finite comparison behind `lem:neutral`. The forbidden
bonds I are the complement of the common test annulus. A local component
is a component formed after ignoring I. Two different local components
may belong to the same component on the whole graph.

For a repeated source pair there is no designated single-colour source
component to avoid. All estimates use current masses and include zero
strengths and vanishing source correlations.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- A nonempty component in the graph of positive bonds off I. -/
def LocalComponent (G : Bonds E V) (I : E → Prop) (N : Counts E) (S : Set V) : Prop :=
  ∃ v, localCluster G N I v = S

/-- A vacuous pair has no designated component. Otherwise S must avoid
the single-current component containing the two prescribed endpoints. -/
def OffSource (G : Bonds E V) (a x : V) (S : Set V) (n : Counts E) : Prop :=
  a = x ∨ ¬Touch G n (· ∈ S) a

theorem localComponent_change (G : Bonds E V) (I : E → Prop) (S : Set V)
    (n m : Counts E) (hS : LocalComponent G I n S)
    (he : ∀ e, incident G S e → n e = m e) : LocalComponent G I m S := by
  obtain ⟨v,hv⟩ := hS
  have h : ∀ e, incident G (localCluster G (0+n) I v) e → n e = m e := by
    simpa only [zero_add, hv] using he
  have hm := localCluster_exposed G I v 0 n m h
  simp only [zero_add, hv] at hm
  exact ⟨v,hm.symm⟩

theorem localComponent_iff (G : Bonds E V) (I : E → Prop) (S : Set V)
    (n m : Counts E) (he : ∀ e, incident G S e → n e = m e) :
    LocalComponent G I n S ↔ LocalComponent G I m S :=
  ⟨fun h => localComponent_change G I S n m h he,
    fun h => localComponent_change G I S m n h (fun e hi => (he e hi).symm)⟩

theorem localCluster_unique (G : Bonds E V) (I : E → Prop) (N : Counts E)
    (S : Set V) (z : V) (hS : LocalComponent G I N S) (hz : z ∈ S) :
    localCluster G N I z = S := by
  obtain ⟨v,hv⟩ := hS
  rw [← hv] at hz ⊢
  have h : Joins G N I v z := hz
  ext w
  exact ⟨fun p => h.trans p, fun p => h.symm.trans p⟩

variable [Fintype E] [DecidableEq V]

/-- Probability of a prescribed component in the local sum of the two
sourceless currents. Their strengths may differ outside the test. -/
def localComponentMass (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (S : Set V) : ℝ :=
  pairW G J K 0 0 (onTotal (fun N => LocalComponent G I N S) (fun _ _ => 1))

theorem localComponentMass_nonneg (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (S : Set V) (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) :
    0 ≤ localComponentMass G J K I S := by
  rw [localComponentMass, pairW_eq_tsum]
  refine tsum_nonneg fun p => mul_nonneg
    (mul_nonneg (W_nonneg G J _ hJ _) (W_nonneg G K _ hK _)) ?_
  unfold onTotal
  split <;> simp

variable [Fintype V]

theorem peel_off_source (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V)
    (F : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hr : Observes (incident G S) F)
    {M : ℝ} (hF : ∀ n, |F n| ≤ M) (hp : ∀ n, 0 ≤ F n) :
    observe G J (pair a x) (fun n => if OffSource G a x S n then F n else 0) ≤
      correlation G J (pair a x) * observe G J 0 F := by
  by_cases ha : a = x
  · subst x
    simp [OffSource, correlation_zero G J hJ]
  · simpa only [OffSource, ha, false_or, ite_not] using
      peel G J S a x F hJ (readsSwept_of_observes _ _ _ hr) hF hp

/-- Peel the second current, holding the first fixed throughout. -/
theorem peel_second (G : Bonds E V) (J K : E → ℝ) (A : Bits V) (b y : V)
    (S : Set V) (F : Counts E → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (hr : ∀ n, Observes (incident G S) (F n))
    {M : ℝ} (hF : ∀ n m, |F n m| ≤ M) (hp : ∀ n m, 0 ≤ F n m) :
    pairW G J K A (pair b y) (fun n m => if OffSource G b y S m then F n m else 0) ≤
      correlation G K (pair b y) * pairW G J K A 0 F := by
  let H := fun n m => if OffSource G b y S m then F n m else 0
  have hH (n m : Counts E) : |H n m| ≤ M := by
    unfold H
    split
    · exact hF _ _
    · exact abs_zero.trans_le ((abs_nonneg _).trans (hF n m))
  rw [pairW_observe _ _ _ _ _ _ hH, pairW_observe _ _ _ _ _ _ hF, ← observe_const_mul]
  have hB (n : Counts E) :
      |correlation G K (pair b y) * observe G K 0 (F n)| ≤
        |correlation G K (pair b y)| * (correlation G K 0 * M) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (observe_abs_le G K 0 hK (hF n)) (abs_nonneg _)
  exact observe_mono G J A hJ
    (fun n => observe_abs_le G K (pair b y) hK (hH n)) hB
    (fun n => peel_off_source G K S b y _ hK (hr n) (hF n) (hp n))

/-- One summand in the actual count. -/
def neutralIndicator (G : Bonds E V) (I : E → Prop) (a x b y : V) (S : Set V)
    (n m : Counts E) : ℝ :=
  if OffSource G b y S m then
    if OffSource G a x S n then
      onTotal (fun N => LocalComponent G I N S) (fun _ _ => 1) n m
    else 0
  else 0

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem neutralIndicator_bound (G : Bonds E V) (I : E → Prop) (a x b y : V) (S : Set V)
    (n m : Counts E) : |neutralIndicator G I a x b y S n m| ≤ 1 := by
  unfold neutralIndicator
  split
  · split
    · exact onTotal_one_bound _ _ _
    · simp
  · simp

/-- The specified candidate component is decided by incident counts, so
sources can be removed successively on the two graphs. -/
theorem neutral_component (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (a x b y : V) (S : Set V) (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) :
    pairW G J K (pair a x) (pair b y) (neutralIndicator G I a x b y S) ≤
      correlation G J (pair a x) * correlation G K (pair b y) *
        localComponentMass G J K I S := by
  let F := onTotal (fun N => LocalComponent G I N S) (fun _ _ => (1 : ℝ))
  let H := fun n m => if OffSource G a x S n then F n m else 0
  have hr (n m n' m' : Counts E) (hn : ∀ e, incident G S e → n e = n' e)
      (hm : ∀ e, incident G S e → m e = m' e) : F n m = F n' m' := by
    apply if_congr _ rfl rfl
    exact localComponent_iff G I S _ _ fun e he => by
      rw [Pi.add_apply, Pi.add_apply, hn _ he, hm _ he]
  have hp (n m : Counts E) : 0 ≤ F n m := by
    unfold F onTotal
    split <;> simp
  have hH (n m : Counts E) : |H n m| ≤ 1 := by
    unfold H
    split
    · exact onTotal_one_bound _ _ _
    · simp
  have hpos (n m : Counts E) : 0 ≤ H n m := by
    unfold H
    split
    · exact hp _ _
    · exact le_rfl
  have hobs (n : Counts E) : Observes (incident G S) (H n) := by
    intro m m' hm
    simp only [H, hr n m n m' (fun _ _ => rfl) hm]
  have h1 := peel_second G J K (pair a x) b y S H hJ hK hobs hH hpos
  have h2 := peel_second G K J 0 a x S (fun m n => F n m) hK hJ
    (fun m n n' hn => hr _ _ _ _ hn (fun _ _ => rfl))
    (fun m n => onTotal_one_bound _ n m) (fun m n => hp n m)
  change pairW G K J 0 (pair a x) (fun m n => H n m) ≤ _ at h2
  rw [pairW_comm G K J 0 (pair a x), pairW_comm G K J 0 0] at h2
  refine h1.trans ?_
  rw [mul_comm (correlation G J (pair a x)), mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (correlation_nonneg G K _ hK)

/-- Count actual local components passing the fixed set criterion Q,
including the requirement of avoiding each nontrivial source component. -/
def neutralCount (G : Bonds E V) (I : E → Prop) (Q : Set V → Prop) (a x b y : V)
    (n m : Counts E) : ℝ :=
  ∑ S : Set V, if Q S then neutralIndicator G I a x b y S n m else 0

theorem neutral_count_le (G : Bonds E V) (J K : E → ℝ) (I : E → Prop) (Q : Set V → Prop)
    (a x b y : V) (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) :
    pairW G J K (pair a x) (pair b y) (neutralCount G I Q a x b y) ≤
      correlation G J (pair a x) * correlation G K (pair b y) *
        ∑ S : Set V, if Q S then localComponentMass G J K I S else 0 := by
  unfold neutralCount
  let F := fun (S : Set V) n m => if Q S then neutralIndicator G I a x b y S n m else 0
  have hf (S : Set V) (_ : S ∈ univ) : ∃ M, ∀ n m, |F S n m| ≤ M := by
    refine ⟨1, fun n m => ?_⟩
    unfold F
    split
    · exact neutralIndicator_bound _ _ _ _ _ _ _ _ _
    · simp
  rw [pairW_finset_sum _ _ _ _ _ _ F hf, mul_sum]
  refine sum_le_sum fun S _ => ?_
  by_cases hs : Q S
  · simp only [F, if_pos hs]
    exact neutral_component G J K I a x b y S hJ hK
  · simp [F, hs, pairW, pairRaw, pairTerm]


/-- Count the sites of a component lying in a specified window. -/
def windowCount (U : Finset V) (S : Set V) : ℝ :=
  ∑ v ∈ U, if v ∈ S then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem windowCount_card (U : Finset V) (S : Set V) :
    windowCount U S = ((U.filter (· ∈ S)).card : ℝ) := by
  rw [windowCount, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

omit [Fintype V] [DecidableEq V] in
theorem windowCount_nonneg (U : Finset V) (S : Set V) : 0 ≤ windowCount U S := by
  rw [windowCount_card]
  exact Nat.cast_nonneg _

omit [Fintype V] [DecidableEq V] in
theorem windowCount_mono (U : Finset V) {S T : Set V} (h : S ⊆ T) :
    windowCount U S ≤ windowCount U T := by
  refine sum_le_sum fun v _ => ?_
  by_cases hv : v ∈ S
  · simp [hv, h hv]
  · simp only [if_neg hv]
    split <;> simp

omit [Fintype V] [DecidableEq V] in
theorem windowCount_one_le (U : Finset V) (S : Set V)
    (h : ∃ v ∈ U, v ∈ S) : 1 ≤ windowCount U S := by
  obtain ⟨v, hv, hs⟩ := h
  rw [windowCount_card]
  have hc : 1 ≤ (U.filter (· ∈ S)).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hs⟩⟩
  exact_mod_cast hc

/-- Charge one pair inside a local component selected by Q. -/
def localMarkMass (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (Q : Set V → Prop) (z w : V) : ℝ :=
  pairW G J K 0 0 (onTotal
    (fun N => Joins G N I z w ∧ Q (localCluster G N I z)) (fun _ _ => 1))

/-- Each connected pair belongs to one and only one local component,
even when different local components are connected in the full sum. -/
theorem localComponent_mark (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (Q : Set V → Prop) (z w : V) :
    (∑ S : Set V, if Q S ∧ z ∈ S ∧ w ∈ S then localComponentMass G J K I S else 0) =
      localMarkMass G J K I Q z w := by
  let F := fun (S : Set V) n m => if Q S ∧ z ∈ S ∧ w ∈ S then
    onTotal (fun N => LocalComponent G I N S) (fun _ _ => 1) n m else 0
  have hf (S : Set V) (_ : S ∈ univ) : ∃ M, ∀ n m, |F S n m| ≤ M := by
    refine ⟨1, fun n m => ?_⟩
    unfold F
    split
    · exact onTotal_one_bound _ _ _
    · simp
  have he (S : Set V) :
      (if Q S ∧ z ∈ S ∧ w ∈ S then localComponentMass G J K I S else 0) =
        pairW G J K 0 0 (F S) := by
    by_cases hs : Q S ∧ z ∈ S ∧ w ∈ S
    · simp only [if_pos hs, F, localComponentMass]
    · simp [F, hs, pairW, pairRaw, pairTerm]
  simp_rw [he]
  rw [← pairW_finset_sum _ _ _ _ _ _ F hf, localMarkMass]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  let C := localCluster G (n+m) I z
  rw [sum_eq_single C]
  · have hc : LocalComponent G I (n+m) C := ⟨z,rfl⟩
    have hz : z ∈ C := Joins.refl _ _ _ _
    have hw : w ∈ C ↔ Joins G (n+m) I z w := Iff.rfl
    by_cases hQ : Q C <;> by_cases hj : Joins G (n+m) I z w <;>
      simp only [F, onTotal, if_pos hc, hz, hw, hQ, hj, and_true, true_and,
        false_and, and_false, if_true, if_false, show localCluster G (n+m) I z = C from rfl]
  · intro S _ hSC
    unfold F
    split
    next h =>
      have hn : ¬LocalComponent G I (n+m) S :=
        fun hl => hSC (localCluster_unique G I _ S z hl h.2.1).symm
      exact if_neg hn
    · rfl
  · simp

omit [Fintype V] [DecidableEq V] in
private theorem mark_sum_aux (Q : Set V → Prop) (S : Set V) (U W : Finset V) (c : ℝ) :
    (if Q S then windowCount U S * windowCount W S * c else 0) =
      ∑ z ∈ U, ∑ w ∈ W, if Q S ∧ z ∈ S ∧ w ∈ S then c else 0 := by
  by_cases h : Q S
  · rw [if_pos h, windowCount, windowCount, sum_mul, sum_mul]
    apply sum_congr rfl
    intro z _
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro w _
    by_cases hz : z ∈ S <;> by_cases hw : w ∈ S <;> simp [h, hz, hw]
  · simp [h]

/-- Weighted counting identity for two arbitrary windows. -/
theorem local_mark_sum (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (Q : Set V → Prop) (U W : Finset V) :
    (∑ S : Set V, if Q S then windowCount U S * windowCount W S *
      localComponentMass G J K I S else 0) =
    ∑ z ∈ U, ∑ w ∈ W, localMarkMass G J K I Q z w := by
  simp_rw [mark_sum_aux Q]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun w _ => localComponent_mark G J K I Q z w

omit [Fintype V] in
theorem local_mark_switch (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (Q : Set V → Prop) (z w : V) (hJK : ∀ e, ¬I e → J e = K e) :
    localMarkMass G J K I Q z w =
      pairW G J K (pair z w) (pair z w) (onTotal
        (fun N => Joins G N I z w ∧ Q (localCluster G N I z)) (fun _ _ => 1)) := by
  have h := fixed_edge_switch G J K I 0 0 (pair z w)
    (fun N => Joins G N I z w ∧ Q (localCluster G N I z)) (fun _ _ => 1)
    hJK (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
    (fun N hp => movable_of_joins G N I z w hp.1)
  simpa only [localMarkMass, zero_add] using h

omit [Fintype V] in
theorem local_mark_bound (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (Q : Set V → Prop) (z w : V)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hJK : ∀ e, ¬I e → J e = K e) :
    localMarkMass G J K I Q z w ≤
      correlation G J (pair z w) * correlation G K (pair z w) := by
  rw [local_mark_switch _ _ _ _ _ _ _ hJK, ← pairW_one]
  apply pairW_mono G J K _ _ hJ hK (onTotal_one_bound _) (fun _ _ => le_of_eq abs_one)
  intro n m _ _
  exact (le_abs_self _).trans (onTotal_one_bound _ n m)

/-- Unnormalised first-colour mass with few sites in a window before
using bonds of I. For the outer window choose r = w. -/
def smallWindowMass (G : Bonds E V) (J : E → ℝ) (I : E → Prop)
    (U : Finset V) (t : ℝ) (z w r : V) : ℝ :=
  observe G J (pair z w)
    (fun n => if windowCount U (localCluster G n I r) < t then 1 else 0)

omit [Fintype V] in
theorem local_mark_small (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (U : Finset V) (t : ℝ) (z w r : V) (hr : r = z ∨ r = w)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hJK : ∀ e, ¬I e → J e = K e) :
    localMarkMass G J K I (fun S => windowCount U S < t) z w ≤
      smallWindowMass G J I U t z w r * correlation G K (pair z w) := by
  let H := fun n => if windowCount U (localCluster G n I r) < t then (1 : ℝ) else 0
  have hH (n : Counts E) : |H n| ≤ 1 := by unfold H; split <;> simp
  have hrhs : pairW G J K (pair z w) (pair z w) (fun n _ => H n) =
      smallWindowMass G J I U t z w r * correlation G K (pair z w) := by
    rw [pairW_observe _ _ _ _ _ _ (fun n _ => hH n), smallWindowMass,
      ← observe_mul_const]
    congr 1
    funext n
    rw [observe_const, mul_comm]
  rw [local_mark_switch _ _ _ _ _ _ _ hJK, ← hrhs]
  apply pairW_mono G J K _ _ hJ hK (onTotal_one_bound _) (fun n _ => hH n)
  intro n m _ _
  unfold onTotal H
  split
  next h =>
    have hj : Joins G (n+m) I z r := by
      rcases hr with rfl|rfl
      · exact Joins.refl _ _ _ _
      · exact h.1
    have hs : localCluster G n I r ⊆ localCluster G (n+m) I z := by
      intro v hv
      exact hj.trans (Joins.mono hv le_self_add)
    rw [if_pos ((windowCount_mono U hs).trans_lt h.2)]
  · split <;> simp


/-- The component meets each of the two prescribed cross sections. -/
def MeetsBoth (P Q : Finset V) (S : Set V) : Prop :=
  (∃ z ∈ P, z ∈ S) ∧ (∃ w ∈ Q, w ∈ S)

omit [Fintype V] [DecidableEq V] in
private theorem window_cover (P Q U W : Finset V) (S : Set V) (s t c : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hc : 0 ≤ c) :
    (if MeetsBoth P Q S then c else 0) ≤
      (if True then windowCount U S * windowCount W S * c else 0) / (s*t) +
      (if windowCount U S < s then windowCount P S * windowCount W S * c else 0) / t +
      (if windowCount W S < t then windowCount P S * windowCount Q S * c else 0) := by
  rw [if_true]
  have hP := windowCount_nonneg P S
  have hQ := windowCount_nonneg Q S
  have hW := windowCount_nonneg W S
  have hU := windowCount_nonneg U S
  have h1 := div_nonneg (mul_nonneg (mul_nonneg hU hW) hc) (mul_pos hs ht).le
  have h2 : 0 ≤ (if windowCount U S < s then windowCount P S * windowCount W S * c else 0)
      / t := by
    apply div_nonneg _ ht.le
    split
    · exact mul_nonneg (mul_nonneg hP hW) hc
    · exact le_rfl
  have h3 : 0 ≤ (if windowCount W S < t then windowCount P S * windowCount Q S * c else 0) := by
    split
    · exact mul_nonneg (mul_nonneg hP hQ) hc
    · exact le_rfl
  by_cases h : MeetsBoth P Q S
  swap
  · rw [if_neg h]
    exact add_nonneg (add_nonneg h1 h2) h3
  rw [if_pos h]
  have hp := windowCount_one_le P S h.1
  have hq := windowCount_one_le Q S h.2
  by_cases hw : windowCount W S < t
  · apply le_trans _ (le_add_of_nonneg_left (add_nonneg h1 h2))
    rw [if_pos hw]
    exact le_mul_of_one_le_left hc (one_le_mul_of_one_le_of_one_le hp hq)
  apply le_trans _ (le_add_of_nonneg_right h3)
  by_cases hu : windowCount U S < s
  · apply le_trans _ (le_add_of_nonneg_left h1)
    rw [if_pos hu, le_div_iff₀ ht, mul_comm c]
    exact mul_le_mul_of_nonneg_right
      ((le_of_not_gt hw).trans (le_mul_of_one_le_left hW hp)) hc
  apply le_trans _ (le_add_of_nonneg_right h2)
  rw [le_div_iff₀ (mul_pos hs ht), mul_comm c]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_of_not_gt hu)
    (le_of_not_gt hw) ht.le hU) hc

/-- If the outer window is not deficient and the inner one is, count all
possible outer-window partners and divide by t. Using only the outer
cross section here would lose a power in the application. -/
theorem local_mass_cover (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (P Q U W : Finset V) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) :
    (∑ S : Set V, if MeetsBoth P Q S then localComponentMass G J K I S else 0) ≤
      (∑ z ∈ U, ∑ w ∈ W, localMarkMass G J K I (fun _ => True) z w) / (s*t) +
      (∑ z ∈ P, ∑ w ∈ W, localMarkMass G J K I
        (fun S => windowCount U S < s) z w) / t +
      (∑ z ∈ P, ∑ w ∈ Q, localMarkMass G J K I
        (fun S => windowCount W S < t) z w) := by
  rw [← local_mark_sum, ← local_mark_sum, ← local_mark_sum]
  simp only [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  simpa only [div_eq_mul_inv, if_true] using window_cover P Q U W S s t _ hs ht
    (localComponentMass_nonneg G J K I S hJ hK)

/-- Finite reduction of lem:neutral, including both deficient cases.
Here P,Q are the cross sections, U,W the thicker windows and s,t
their size thresholds. Only the geometric upper bounds on correlations
and on the two single-colour small-window masses remain to be supplied.
There is no division by a small or vanishing source correlation. -/
theorem neutral_crossing_bound (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (a x b y : V) (P Q U W : Finset V) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hJK : ∀ e, ¬I e → J e = K e) :
    pairW G J K (pair a x) (pair b y) (neutralCount G I (MeetsBoth P Q) a x b y) ≤
      correlation G J (pair a x) * correlation G K (pair b y) *
      ((∑ z ∈ U, ∑ w ∈ W, correlation G J (pair z w) * correlation G K (pair z w)) / (s*t) +
       (∑ z ∈ P, ∑ w ∈ W, smallWindowMass G J I U s z w z * correlation G K (pair z w)) / t +
       (∑ z ∈ P, ∑ w ∈ Q, smallWindowMass G J I W t z w w * correlation G K (pair z w))) := by
  apply (neutral_count_le G J K I _ a x b y hJ hK).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (correlation_nonneg G J _ hJ)
    (correlation_nonneg G K _ hK))
  apply (local_mass_cover G J K I P Q U W s t hs ht hJ hK).trans
  refine add_le_add (add_le_add (div_le_div_of_nonneg_right ?_ (mul_pos hs ht).le)
    (div_le_div_of_nonneg_right ?_ ht.le)) ?_
  · exact sum_le_sum fun z _ => sum_le_sum fun w _ =>
      local_mark_bound G J K I _ z w hJ hK hJK
  · exact sum_le_sum fun z _ => sum_le_sum fun w _ =>
      local_mark_small G J K I U s z w z (.inl rfl) hJ hK hJK
  · exact sum_le_sum fun z _ => sum_le_sum fun w _ =>
      local_mark_small G J K I W t z w w (.inr rfl) hJ hK hJK

end
end IsingCurrent
