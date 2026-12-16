import Ising4D.formal.PriceExtend

/-!
# Whole, inner and displaced components under one current law

Each recorded triple is read on the uncoloured sum of an actual
supplemented pair. A mark restricts this finite measure to triples
whose whole component contains the mark. The resulting measure
is left unnormalised. After switching, all three components are
still read on the same sum.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset ConnectedHit Simultaneous Ordered Triple Detector
open scoped Classical

variable {E V : Type*}

/-- In order, the whole component K, the earlier one S and the
component H reached from v in the displaced observation window. -/
abbrev View (V : Type*) := Set V × Set V × Set V

def read (G : Bonds E V) (a v : V) (I O : E → Prop) (N : Counts E) : View V :=
  (cluster G N a,localCluster G N I a,localCluster G N O v)

def atMark (μ : View V → ℝ) (v : V) (t : View V) : ℝ := if v ∈ t.1 then μ t else 0

theorem atMark_nonneg {μ : View V → ℝ} (hm : ∀ t, 0 ≤ μ t) (v : V) (t : View V) :
    0 ≤ atMark μ v t := by
  unfold atMark
  split
  · exact hm t
  · exact le_rfl

theorem atMark_mem {μ : View V → ℝ} {v : V} {t : View V} (h : atMark μ v t ≠ 0) :
    v ∈ t.1 := by_contra fun hn => h (if_neg hn)

variable [Fintype V]

theorem atMark_integral (μ : View V → ℝ) (v : V) (f : View V → ℝ) :
    integral (atMark μ v) f = integral μ (fun t => if v ∈ t.1 then f t else 0) := by
  refine sum_congr rfl fun t _ => ?_
  by_cases hv : v ∈ t.1 <;> simp [atMark,hv]

variable [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ)

def push {α : Type*} (a : V) (h : V → ℝ) (R : Counts E → α) (s : α) : ℝ :=
  ∑ x, h x * eventMass G J (pair a x) 0 (fun N => R N = s)

theorem push_nonneg {α : Type*} (a : V) (h : V → ℝ) (R : Counts E → α)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (s : α) :
    0 ≤ push G J a h R s :=
  sum_nonneg fun x _ => mul_nonneg (hh x) (eventMass_nonneg _ _ _ _ _ hJ)

theorem push_support {α : Type*} (a : V) (h : V → ℝ) (R : Counts E → α) (s : α)
    (hs : push G J a h R s ≠ 0) : ∃ N, R N = s := by
  by_contra ht
  apply hs
  refine sum_eq_zero fun x _ => ?_
  rw [eventMass_zero G J _ _ (fun n m _ _ he => ht ⟨n+m,he⟩),mul_zero]

theorem push_integral {α : Type*} [Fintype α] (a : V) (h : V → ℝ)
    (R : Counts E → α) (f : α → ℝ) :
    integral (push G J a h R) f =
      ∑ x, h x * pairW G J J (pair a x) 0 (fun n m => f (R (n+m))) := by
  unfold integral push
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [pairW_by_total G J _ _ R f,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

def law (a v : V) (h : V → ℝ) (I O : E → Prop) (S : Set V) : View V → ℝ :=
  push G (eraseSites G S J) a (terminalWeight h S a) (read G a v I O)

theorem law_nonneg (a v : V) (h : V → ℝ) (I O : E → Prop) (S : Set V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (t : View V) :
    0 ≤ law G J a v h I O S t :=
  push_nonneg _ _ _ _ _ (eraseSites_nonneg _ _ _ hJ) (terminalWeight_nonneg hh _ _) t

theorem law_support (a v : V) (h : V → ℝ) (I O : E → Prop) (S : Set V)
    (t : View V) (ht : law G J a v h I O S t ≠ 0) : ∃ N, read G a v I O N = t :=
  push_support _ _ _ _ _ _ ht

theorem law_empty (a v : V) (h : V → ℝ) (I O : E → Prop) :
    law G J a v h I O ∅ = push G J a h (read G a v I O) := by
  simp [law,show terminalWeight h ∅ a = h by funext x; simp [terminalWeight]]

/-- Projecting to K gives the actual depleted component law. -/
theorem law_whole (a v : V) (h : V → ℝ) (I O : E → Prop) (S : Set V) (f : Set V → ℝ) :
    integral (law G J a v h I O S) (fun t => f t.1) =
      integral (armLaw G J h a S) f := by
  rw [law,push_integral]
  simp only [integral,armLaw,source,arm,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change terminalWeight h S a x * pairW _ _ _ _ _
    (fun n m => f (cluster G (n+m) a)) = _
  rw [pairW_by_total _ _ _ _ (fun N => cluster G N a) f,mul_sum]
  refine sum_congr rfl fun K _ => ?_
  by_cases hx : a ∈ S ∨ x ∈ S
  · simp [terminalWeight,depletedMass,hx]
  · simp only [terminalWeight,depletedMass,if_neg hx,clusterMass,mul_assoc]

/-- A tested marked visit. The terminal factor on the switched arm is
still the original weight tested against the original deleted labels. -/
theorem law_visit (a v : V) (h : V → ℝ) (I O : E → Prop) (S : Set V) (f : View V → ℝ) :
    integral (atMark (law G J a v h I O S) v) f =
      ∑ x, terminalWeight h S a x * pairW G (eraseSites G S J) (eraseSites G S J)
        (pair a v) (pair v x) (fun n m => f (read G a v I O (n+m))) := by
  have hf (N) : |f (read G a v I O N)| ≤ ∑ t, |f t| :=
    single_le_sum (f := fun t => |f t|) (fun _ _ => abs_nonneg _) (mem_univ _)
  rw [atMark_integral,law,push_integral]
  exact sum_congr rfl fun x _ => congrArg _ (weighted_visit G _ a x v
    (fun N => f (read G a v I O N)) hf)

theorem law_mark_mass (a v : V) (h : V → ℝ) (I O : E → Prop) (S : Set V) :
    (∑ t, atMark (law G J a v h I O S) v t) =
      remaining G J S a v * amount G J h v S := by
  have ht := atMark_integral (law G J a v h I O S) v (fun _ => 1)
  rw [law_whole G J a v h I O S (fun K => if v ∈ K then 1 else 0)] at ht
  simp only [integral,mul_one] at ht
  rw [ht]
  simp only [armLaw,source,arm,sum_mul]
  rw [sum_comm]
  unfold amount row
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,← depleted_visit]
  rw [mul_sum]
  refine sum_congr rfl fun K _ => ?_
  by_cases hv : v ∈ K <;> simp [hv]

/-- Reference measure at the earlier site, before the second row. -/
def earlier (a : V) (h : V → ℝ) (I : E → Prop) : Set V → ℝ :=
  push G J a h (fun N => localCluster G N I a)

theorem earlier_amount (a b : V) (h k : V → ℝ) (r : V → ℕ) (d : ℕ) :
    integral (earlier G J a h (above G r d)) (amount G J k b) =
      localAmount G J a b h k r d := by
  let R := fun N => localCluster G N (above G r d) a
  have he (x y) : pairW G J J (pair a x) 0
      (fun n m => remaining G J (R (n+m)) b y) =
        ∑ T, eventMass G J (pair a x) 0 (fun N => R N = T) * remaining G J T b y :=
    pairW_by_total G J _ _ R (fun T => remaining G J T b y)
  change _ = average h k (fun x y => pairW G J J (pair a x) 0
    (fun n m => remaining G J (R (n+m)) b y))
  simp_rw [he]
  rw [average_sum]
  refine sum_congr rfl fun T _ => ?_
  exact (average_mul h k (fun x => eventMass G J (pair a x) 0 (fun N => R N = T))
    (fun y => remaining G J T b y)).symm

/-- The two-arm reference law at the distant mark. No terminal is
normalised again after moving the root. -/
def remote (v : V) (h k : V → ℝ) (O : E → Prop) (T : Set V) : ℝ :=
  average h k (fun x y => eventMass G J (pair v x) (pair v y)
    (fun N => localCluster G N O v = T))

theorem remote_nonneg (v : V) (h k : V → ℝ) (O : E → Prop)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) (T : Set V) :
    0 ≤ remote G J v h k O T :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hh x) (hk y)) (eventMass_nonneg _ _ _ _ _ hJ)

theorem remote_integral (v : V) (h k : V → ℝ) (O : E → Prop) (f : Set V → ℝ) :
    integral (remote G J v h k O) f =
      average h k (fun x y => pairW G J J (pair v x) (pair v y)
        (fun n m => f (localCluster G (n+m) O v))) := by
  unfold integral remote average
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [pairW_by_total _ _ _ _ (fun N => localCluster G N O v) f,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem remote_mass (v : V) (h k : V → ℝ) (O : E → Prop) :
    (∑ T, remote G J v h k O T) = amount G J h v ∅ * amount G J k v ∅ := by
  have he := remote_integral G J v h k O (fun _ => 1)
  simp only [integral,mul_one,pairW_one] at he
  rw [he,average_mul]
  simp only [amount,row,remaining_empty]

end
end IsingCurrent.Price
