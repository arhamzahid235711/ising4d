import Ising4D.formal.Terminal
import Ising4D.formal.Peel

/-!
# A marked visit with two different target graphs

This finite comparison keeps a single joint test of both end restrictions,
the terminal label and the total counts across the middle. After switching,
both current laws may have their strengths increased away from their own
observed edges. The middle sum requires observing those edges in both laws.

The error includes the bad mass of the switched pair, the change in total
source mass and the two partition losses. No inverse source mass occurs.
The logarithmic separation estimates and replacement of a raw visit by a
local marker are separate steps in the analytical argument.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- A joint test of two count restrictions. Its arguments may interact. -/
def PairObserves (I O : E → Prop) (F : Counts E → Counts E → ℝ) : Prop :=
  ∀ n m n' m', (∀ e, I e → n e = n' e) → (∀ e, O e → m e = m' e) →
    F n m = F n' m'

/-- The first input is the uncoloured total on the middle set U.
The other two are the individual counts on I and O. -/
def MiddleTest (I O U : E → Prop) (F : Counts E → Counts E → Counts E → ℝ) : Prop :=
  ∀ N n m N' n' m', (∀ e, U e → N e = N' e) →
    (∀ e, I e → n e = n' e) → (∀ e, O e → m e = m' e) →
    F N n m = F N' n' m'

theorem MiddleTest.joint {I O U : E → Prop} {F : Counts E → Counts E → Counts E → ℝ}
    (h : MiddleTest I O U F) : Joint I O F :=
  fun N n m n' m' => h N n m N n' m' (fun _ _ => rfl)

theorem MiddleTest.observes {I O U : E → Prop} {F : Counts E → Counts E → Counts E → ℝ}
    (h : MiddleTest I O U F) :
    PairObserves (fun e => I e ∨ U e) (fun e => O e ∨ U e) (fun n m => F (n+m) n m) := by
  intro n m n' m' hi ho
  refine h _ _ _ _ _ _ ?_ (fun e he => hi e (.inl he)) (fun e he => ho e (.inl he))
  intro e he
  rw [Pi.add_apply, Pi.add_apply, hi e (.inr he), ho e (.inr he)]

variable [Fintype E] [DecidableEq V]

theorem pairW_const (G : Bonds E V) (J K : E → ℝ) (A B : Bits V) (M : ℝ) :
    pairW G J K A B (fun _ _ => M) = M * (correlation G J A * correlation G K B) := by
  rw [mul_comm M, ← pairW_one, ← pairW_mul_const]
  simp only [one_mul]

theorem pairW_abs_le_mass (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) {F : Counts E → Counts E → ℝ}
    {M : ℝ} (hF : ∀ n m, |F n m| ≤ M) :
    |pairW G J K A B F| ≤ M * (correlation G J A * correlation G K B) := by
  have h := pairW_abs_bound G J K A B hJ hK (fun _ => True) F hF
  have he (g : Counts E → Counts E → ℝ) : onTotal (fun _ => True) g = g := by
    funext n m
    simp [onTotal]
  simpa only [he, pairW_one] using h

/-- Projection domination on a product of two source masses. The sets
of observed bonds need not be disjoint. -/
theorem pair_sgdom (G : Bonds E V) (J L K H : E → ℝ) (I O : E → Prop)
    (A B : Bits V) (F : Counts E → Counts E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (hH : ∀ e, 0 ≤ H e) (hKJ : K ≤ J) (hHL : H ≤ L)
    (hI : ∀ e, I e → K e = J e) (hO : ∀ e, O e → H e = L e)
    (hF : PairObserves I O F) (hPos : ∀ n m, 0 ≤ F n m)
    {M : ℝ} (hBound : ∀ n m, |F n m| ≤ M) :
    partition_ratio G J K I * partition_ratio G L H O * pairW G K H A B F ≤
      pairW G J L A B F := by
  have hJ (e : E) := (hK e).trans (hKJ e)
  have hL (e : E) := (hH e).trans (hHL e)
  have hr := partition_ratio_pos G L H O hL hH
  let f := fun n => observe G H B (F n)
  have hf : Observes I f := by
    intro n n' hn
    have he : F n = F n' := funext fun m => hF n m n' m hn (fun _ _ => rfl)
    simp only [f, he]
  have hp (n : Counts E) := observe_nonneg G H B hH (hPos n)
  have hb (n : Counts E) := observe_abs_le G H B hH (hBound n)
  have h1 := sgdom G J K I A f hK hKJ hI hf hp hb
  rw [pairW_observe _ _ _ _ _ F hBound, pairW_observe _ _ _ _ _ F hBound,
    mul_comm (partition_ratio G J K I), mul_assoc]
  apply (mul_le_mul_of_nonneg_left h1 hr.le).trans
  rw [← observe_const_mul]
  apply observe_mono G J A hJ
    (L := partition_ratio G L H O * (correlation G H B * M)) _
    (fun n => observe_abs_le G L B hL (hBound n))
  · intro n
    exact sgdom G L H O B (F n) hH hHL hO
      (fun m m' hm => hF n m n m' (fun _ _ => rfl) hm) (hPos n) (hBound n)
  · intro n
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (hb n) hr.le

private theorem signed_dom_bound {x y C D r : ℝ} (hr : r ≤ 1) (hy : |y| ≤ D)
    (hp : r * (D + y) ≤ C + x) (hm : r * (D - y) ≤ C - x) :
    |x-y| ≤ C-D+2*(1-r)*D := by
  have hr' := sub_nonneg.mpr hr
  have hy1 := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hr'
  have hy2 := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hr'
  apply abs_le.mpr
  constructor
  · linarith only [hp, hy2]
  · linarith only [hm, hy1]

/-- Signed product comparison with one combined loss. This retains both
source correlations on the partition error, even if one is very small. -/
theorem pair_sgdom_tv (G : Bonds E V) (J L K H : E → ℝ) (I O : E → Prop)
    (A B : Bits V) (F : Counts E → Counts E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (hH : ∀ e, 0 ≤ H e) (hKJ : K ≤ J) (hHL : H ≤ L)
    (hI : ∀ e, I e → K e = J e) (hO : ∀ e, O e → H e = L e)
    (hF : PairObserves I O F) {M : ℝ} (hBound : ∀ n m, |F n m| ≤ M) :
    |pairW G J L A B F - pairW G K H A B F| ≤
      M * (correlation G J A * correlation G L B) -
      M * (correlation G K A * correlation G H B) +
      2 * (1 - partition_ratio G J K I * partition_ratio G L H O) *
        (M * (correlation G K A * correlation G H B)) := by
  have hL (e : E) := (hH e).trans (hHL e)
  have hr := mul_le_one₀ (partition_ratio_le_one G J K I hK hKJ hI)
    (partition_ratio_pos G L H O hL hH).le (partition_ratio_le_one G L H O hH hHL hO)
  have hc (_ _ : Counts E) : |M| ≤ |M| := le_rfl
  apply signed_dom_bound hr (pairW_abs_le_mass G K H A B hK hH hBound)
  · have hp := pair_sgdom G J L K H I O A B (fun n m => M + F n m) hK hH hKJ hHL hI hO
      (fun n m n' m' hn hm => congrArg (fun x => M + x) (hF n m n' m' hn hm))
      (fun n m => by
        change 0 ≤ M + F n m
        linarith only [(abs_le.mp (hBound n m)).1])
      (fun n m => (abs_add_le _ _).trans (add_le_add (hc n m) (hBound n m)))
    rw [pairW_add _ _ _ _ _ _ _ hc hBound, pairW_add _ _ _ _ _ _ _ hc hBound,
      pairW_const, pairW_const] at hp
    exact hp
  · have hm := pair_sgdom G J L K H I O A B (fun n m => M - F n m) hK hH hKJ hHL hI hO
      (fun n m n' m' hn hm => congrArg (fun x => M - x) (hF n m n' m' hn hm))
      (fun n m => sub_nonneg.mpr (abs_le.mp (hBound n m)).2)
      (fun n m => (abs_sub _ _).trans (add_le_add (hc n m) (hBound n m)))
    rw [pairW_difference _ _ _ _ _ _ _ hc hBound, pairW_difference _ _ _ _ _ _ _ hc hBound,
      pairW_const, pairW_const] at hm
    exact hm


/-- Twice the loss of the two partition ratios. The middle edges need
to be retained for both comparisons. -/
def insertionPenalty (G : Bonds E V) (J L D : E → ℝ) (I O U : E → Prop) : ℝ :=
  2 * (1 - partition_ratio G J D (fun e => I e ∨ U e) *
    partition_ratio G L D (fun e => O e ∨ U e))

/-- Single-graph crossing term, measured in the two sourceless systems. -/
def partitionCrossing (G : Bonds E V) (J : E → ℝ)
    (W P : E → Prop) (A B : V → Prop) : ℝ :=
  pairW G J (eraseBonds (fun e => W e ∨ P e) J) 0 0
    (onTotal (fun N => ¬Separated G N A B) (fun _ _ => 1))

theorem insertionPenalty_le (G : Bonds E V) (J L D : E → ℝ)
    (I O U P Q : E → Prop) (A B C H : V → Prop)
    (hD : ∀ e, 0 ≤ D e) (hJ : D ≤ J) (hL : D ≤ L)
    (hP : ∀ e, ¬P e → D e = J e) (hQ : ∀ e, ¬Q e → D e = L e)
    (hi : ∀ e, I e ∨ U e → ¬P e) (ho : ∀ e, O e ∨ U e → ¬Q e)
    (ha : ∀ e, I e ∨ U e → A (G.left e)) (hb : ∀ e, P e → B (G.left e))
    (hc : ∀ e, O e ∨ U e → C (G.left e)) (hh : ∀ e, Q e → H (G.left e)) :
    insertionPenalty G J L D I O U ≤ 2 *
      (partitionCrossing G J (fun e => I e ∨ U e) P A B +
        partitionCrossing G L (fun e => O e ∨ U e) Q C H) := by
  let I' := fun e => I e ∨ U e
  let O' := fun e => O e ∨ U e
  have hf := partition_ratio_crossing G J D I' P A B hD hJ hP hi ha hb
  have hg := partition_ratio_crossing G L D O' Q C H hD hL hQ ho hc hh
  have h1 := partition_ratio_le_one G J D I' hD hJ (fun e he => hP _ (hi e he))
  have h2 := partition_ratio_le_one G L D O' hD hL (fun e he => hQ _ (ho e he))
  have hp := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply le_trans _ (add_le_add hf hg)
  change 1 - partition_ratio G J D I' * partition_ratio G L D O' ≤ _
  linarith only [hp]

/-- Raw single-site marked input, retaining both end tests in the first current. -/
def visitIntegral (G : Bonds E V) (D : E → ℝ) (a x z : V)
    (F : Counts E → Counts E → Counts E → ℝ) : ℝ :=
  pairW G D D (pair a x) 0 (onTotal (fun N => Joined G N a z)
    (fun n m => F (n+m) n n))

/-- The two restrictions are now read in different currents. -/
def armIntegral (G : Bonds E V) (J L : E → ℝ) (a x z : V)
    (F : Counts E → Counts E → Counts E → ℝ) : ℝ :=
  pairW G J L (pair a z) (pair z x) (fun n m => F (n+m) n m)

def insertionException (G : Bonds E V) (D : E → ℝ)
    (A B : V → Prop) (a x z : V) : ℝ :=
  pairW G D D (pair a z) (pair z x) (eventTest (InsertionBad G A B a x))

variable [Fintype V]

/-- The switched exceptional mass is bounded on D,D. The comparison
then changes the two outgoing graphs to J,L, keeping the whole test.
The external weights may increase from v to u to restore terminals. -/
theorem gap_insert_single (G : Bonds E V) (J L D : E → ℝ) (I O U : E → Prop)
    (A B : V → Prop) (a x z : V) (F : Counts E → Counts E → Counts E → ℝ)
    (hD : ∀ e, 0 ≤ D e) (hJ : D ≤ J) (hL : D ≤ L)
    (hI : ∀ e, I e ∨ U e → D e = J e) (hO : ∀ e, O e ∨ U e → D e = L e)
    (ha : ∀ e, I e → A (G.left e)) (hb : ∀ e, O e → B (G.left e))
    (hF : MiddleTest I O U F) {M : ℝ} (hBound : ∀ N n m, |F N n m| ≤ M)
    {v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    |v * visitIntegral G D a x z F - u * armIntegral G J L a x z F| ≤
      M * (2 * (v * insertionException G D A B a x z) +
        (u * (correlation G J (pair a z) * correlation G L (pair z x)) -
          v * (correlation G D (pair a z) * correlation G D (pair z x))) +
        insertionPenalty G J L D I O U *
          (v * (correlation G D (pair a z) * correlation G D (pair z x)))) := by
  have hf (n m : Counts E) := hBound (n+m) n m
  have hi : |visitIntegral G D a x z F - armIntegral G D D a x z F| ≤
      2 * M * insertionException G D A B a x z :=
    tested_insertion G D I O A B a x z F hD ha hb hF.joint hBound
  have hx := pairW_abs_le_mass G J L (pair a z) (pair z x)
    (fun e => (hD e).trans (hJ e)) (fun e => (hD e).trans (hL e))
    (F := fun n m => F (n+m) n m) hf
  have ht := pair_sgdom_tv G J L D D _ _ (pair a z) (pair z x) _
    hD hD hJ hL hI hO hF.observes hf
  have hw := weighted_tv_bound hv hvu hx ht
  let X := visitIntegral G D a x z F
  let Y := armIntegral G D D a x z F
  let Z' := armIntegral G J L a x z F
  rw [show v*X-u*Z' = v*(X-Y) - (u*Z'-v*Y) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg hv]
  refine (add_le_add (mul_le_mul_of_nonneg_left hi hv) hw).trans_eq ?_
  unfold insertionPenalty
  ring

/-- A short arm carries both labels a,z. The long arm carries z,x.
Each is masked by its own removed vertices. -/
def armWeight (h : V → ℝ) (S T : Set V) (a x z : V) : ℝ :=
  terminalWeight (fun _ => 1) S a z * terminalWeight h T z x

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem armWeight_common (h : V → ℝ) (S : Set V) (a x z : V) (hz : z ∉ S) :
    armWeight h S S a x z = terminalWeight h S a x := by
  by_cases ha : a ∈ S <;> by_cases hx : x ∈ S <;>
    simp [armWeight, terminalWeight, ha, hx, hz]

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem armWeight_restore (h : V → ℝ) (S T : Set V) (a x z : V)
    (hh : ∀ x, 0 ≤ h x) (hz : z ∉ S ∪ T) :
    terminalWeight h (S ∪ T) a x ≤ armWeight h S T a x z := by
  rw [← armWeight_common h _ a x z hz]
  have h1 (_ : V) : 0 ≤ (1 : ℝ) := zero_le_one
  exact mul_le_mul (terminalWeight_antitone h1 a z Set.subset_union_left)
    (terminalWeight_antitone hh z x Set.subset_union_right)
    (terminalWeight_nonneg hh _ _ _) (terminalWeight_nonneg h1 _ _ _)

/-- Full source mass on the two different graphs. -/
def armMass (G : Bonds E V) (J L : E → ℝ) (S T : Set V) (a z : V)
    (h : V → ℝ) : ℝ :=
  terminalWeight (fun _ => 1) S a z * correlation G J (pair a z) *
    terminalRow G L T z h

theorem armMass_eq_sum (G : Bonds E V) (J L : E → ℝ) (S T : Set V) (a z : V)
    (h : V → ℝ) :
    armMass G J L S T a z h =
      ∑ x, armWeight h S T a x z *
        (correlation G J (pair a z) * correlation G L (pair z x)) := by
  rw [armMass, terminalRow_eq_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold armWeight
  ac_rfl

omit [Fintype V] in
theorem armMass_nonneg (G : Bonds E V) (J L : E → ℝ) (S T : Set V) (a z : V)
    (h : V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hL : ∀ e, 0 ≤ L e) (hh : ∀ x, 0 ≤ h x) :
    0 ≤ armMass G J L S T a z h :=
  mul_nonneg (mul_nonneg (terminalWeight_nonneg (fun _ => zero_le_one) _ _ _)
    (correlation_nonneg _ _ _ hJ)) (terminalRow_nonneg _ _ _ _ _ hL hh)


theorem armMass_common (G : Bonds E V) (D : E → ℝ) (S : Set V) (a z : V)
    (h : V → ℝ) (hz : z ∉ S) :
    armMass G D D S S a z h =
      ∑ x, terminalWeight h S a x *
        (correlation G D (pair a z) * correlation G D (pair z x)) := by
  rw [armMass_eq_sum]
  exact sum_congr rfl fun x _ => by rw [armWeight_common h S a x z hz]

/-- The raw one-visit integral on a single graph with an independent
sourceless supplement. The endpoint x remains available to the test. -/
def terminalVisit (G : Bonds E V) (D : E → ℝ) (S : Set V) (a z : V)
    (h : V → ℝ) (F : V → Counts E → Counts E → Counts E → ℝ) : ℝ :=
  ∑ x, terminalWeight h S a x * visitIntegral G D a x z (F x)

/-- The product of the two outgoing masses against one joint test. -/
def splitVisit (G : Bonds E V) (J L : E → ℝ) (S T : Set V) (a z : V)
    (h : V → ℝ) (F : V → Counts E → Counts E → Counts E → ℝ) : ℝ :=
  ∑ x, armWeight h S T a x z * armIntegral G J L a x z (F x)

/-- The three costs before multiplying by the test bound. -/
def insertionError (G : Bonds E V) (J L D : E → ℝ) (I O U : E → Prop)
    (A B : V → Prop) (S T : Set V) (a z : V) (h : V → ℝ) : ℝ :=
  2 * (∑ x, terminalWeight h (S ∪ T) a x * insertionException G D A B a x z) +
    (armMass G J L S T a z h - armMass G D D (S ∪ T) (S ∪ T) a z h) +
    insertionPenalty G J L D I O U * armMass G D D (S ∪ T) (S ∪ T) a z h

/-- The raw finite comparison at one specified mark. Take D with both
reductions, J keeping only the inner reductions and L only the outer.
S and T mask the respective deleted sites. No decay estimate is assumed. -/
theorem gap_insert (G : Bonds E V) (J L D : E → ℝ) (I O U : E → Prop)
    (A B : V → Prop) (S T : Set V) (a z : V) (h : V → ℝ)
    (F : V → Counts E → Counts E → Counts E → ℝ)
    (hD : ∀ e, 0 ≤ D e) (hJ : D ≤ J) (hL : D ≤ L)
    (hI : ∀ e, I e ∨ U e → D e = J e) (hO : ∀ e, O e ∨ U e → D e = L e)
    (ha : ∀ e, I e → A (G.left e)) (hb : ∀ e, O e → B (G.left e))
    (hh : ∀ x, 0 ≤ h x) (hz : z ∉ S ∪ T) (hF : ∀ x, MiddleTest I O U (F x))
    {M : ℝ} (hBound : ∀ x N n m, |F x N n m| ≤ M) :
    |terminalVisit G D (S ∪ T) a z h F - splitVisit G J L S T a z h F| ≤
      M * insertionError G J L D I O U A B S T a z h := by
  unfold terminalVisit splitVisit insertionError
  rw [← sum_sub_distrib, armMass_common G D _ a z h hz, armMass_eq_sum,
    mul_sum, ← sum_sub_distrib, mul_sum (ι := V) (a := insertionPenalty G J L D I O U),
    ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x _ => ?_
  exact gap_insert_single G J L D I O U A B a x z (F x) hD hJ hL hI hO ha hb (hF x)
    (hBound x) (terminalWeight_nonneg hh _ _ _) (armWeight_restore h S T a x z hh hz)

/-- Sum over arbitrarily weighted visit sites. The test may depend jointly
on the mark, terminal and two sets of current counts. Choosing the weight
`1 / s` on a band gives the raw marker used before capping or localisation. -/
theorem gap_insert_band (G : Bonds E V) (J L D : E → ℝ) (I O U : E → Prop)
    (A B : V → Prop) (S T : Set V) (a : V) (h : V → ℝ) (P : Finset V) (w : V → ℝ)
    (F : V → V → Counts E → Counts E → Counts E → ℝ)
    (hD : ∀ e, 0 ≤ D e) (hJ : D ≤ J) (hL : D ≤ L)
    (hI : ∀ e, I e ∨ U e → D e = J e) (hO : ∀ e, O e ∨ U e → D e = L e)
    (ha : ∀ e, I e → A (G.left e)) (hb : ∀ e, O e → B (G.left e))
    (hh : ∀ x, 0 ≤ h x) (hw : ∀ z ∈ P, 0 ≤ w z) (hz : ∀ z ∈ P, z ∉ S ∪ T)
    (hF : ∀ z ∈ P, ∀ x, MiddleTest I O U (F z x))
    {M : ℝ} (hBound : ∀ z ∈ P, ∀ x N n m, |F z x N n m| ≤ M) :
    |(∑ z ∈ P, w z * terminalVisit G D (S ∪ T) a z h (F z)) -
      ∑ z ∈ P, w z * splitVisit G J L S T a z h (F z)| ≤
      M * ∑ z ∈ P, w z * insertionError G J L D I O U A B S T a z h := by
  rw [← sum_sub_distrib, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun z hP => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw z hP), mul_left_comm M]
  exact mul_le_mul_of_nonneg_left
    (gap_insert G J L D I O U A B S T a z h (F z) hD hJ hL hI hO ha hb hh
      (hz z hP) (hF z hP) (hBound z hP)) (hw z hP)

end
end IsingCurrent
