import Ising4D.formal.Terminal
import Ising4D.formal.Exposure
import Ising4D.formal.Hole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two ordered losses in a finite Ising system

Deletion follows the same linear order in both sums. Splitting a sum of
charges uses no symmetry of the deleted graphs. The marked component
identity gives the matching total. All terminal weights are kept fixed
when the graph changes.

The finite current theorems discharge the exposure, switching and
telescoping identities. The quantitative premises of current_two_sided
and current_three are explicit inputs. They still need a lattice proof.
-/

namespace IsingCurrent.Ordered

open Finset
open scoped Classical

noncomputable section

section Order

variable {V : Type*} [LinearOrder V]

/-- Earlier sites of a prospective hole set in the chosen order. -/
def prior (P : Finset V) (z : V) : Finset V := P.filter (· < z)

/-- Increment in the loss of a row when deleting one more site. -/
def charge (R : Set V → ℝ) (P : Finset V) (z : V) : ℝ :=
  R ↑(prior P z) - R ↑(insert z (prior P z))

theorem charge_nonneg (R : Set V → ℝ) (hR : Antitone R) (P : Finset V) (z : V) :
    0 ≤ charge R P z := by
  exact sub_nonneg.mpr (hR (show (↑(prior P z) : Set V) ⊆ ↑(insert z (prior P z))
      from fun _ h => mem_insert_of_mem h))

theorem telescope (R : Set V → ℝ) (P : Finset V) :
    ∑ z ∈ P, charge R P z = R ∅ - R ↑P := by
  refine Finset.induction_on_max P (by simp) ?_
  intro z S hz ih
  have hzs : z ∉ S := fun h => lt_irrefl z (hz z h)
  have hprior : prior (insert z S) z = S := by
    rw [prior, filter_insert, if_neg (lt_irrefl z), filter_true_of_mem hz]
  have hrest : ∑ y ∈ S, charge R (insert z S) y = ∑ y ∈ S, charge R S y := by
    refine sum_congr rfl fun y hy => ?_
    have he : prior (insert z S) y = prior S y := by
      rw [prior, prior, filter_insert, if_neg (not_lt.mpr (hz y hy).le)]
    rw [charge, charge, he]
  rw [sum_insert hzs, hrest, ih, charge, hprior]
  ring

/-- The lower part is the exact response to deleting just the earlier sites. -/
theorem before_telescope (R : Set V → ℝ) (P : Finset V) (o : V) :
    ∑ z ∈ P with z < o, charge R P z = R ∅ - R ↑(prior P o) := by
  rw [← telescope R (prior P o)]
  refine sum_congr rfl fun z hz => ?_
  have hzo := (mem_filter.mp hz).2
  have he : prior (prior P o) z = prior P z := by
    ext x
    simp only [prior, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hzo⟩, h.2⟩⟩
  rw [charge, charge, he]

/-- Both halves retain the original exposure order. The mark itself is separate. -/
theorem split_telescope (R : Set V → ℝ) (P : Finset V) (o : V) :
    (∑ z ∈ P with z < o, charge R P z) + (if o ∈ P then charge R P o else 0) +
      (∑ z ∈ P with o < z, charge R P z) = R ∅ - R ↑P := by
  rw [← telescope R P, ← sum_filter_add_sum_filter_not P (fun z => z < o) (charge R P)]
  have h : (P.filter (fun z => ¬z < o)).filter (· = o) = P.filter (· = o) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, by rw [hx.2]; simp⟩, hx.2⟩⟩
  have h' : (P.filter (fun z => ¬z < o)).filter (fun z => ¬z = o) = P.filter (o < ·) := by
    ext x
    simp only [mem_filter, not_lt]
    exact ⟨fun hx => ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (Ne.symm hx.2)⟩,
      fun hx => ⟨⟨hx.1, hx.2.le⟩, hx.2.ne'⟩⟩
  rw [add_assoc, ← sum_filter_add_sum_filter_not (P.filter (fun z => ¬z < o))
    (fun z => z = o) (charge R P), h, h']
  rw [filter_eq']
  split <;> simp

variable [Fintype V]

def early (R : Set V → ℝ) (o : V) (P : Set V) : ℝ :=
  ∑ z ∈ P.toFinset with z < o, charge R P.toFinset z

def middle (R : Set V → ℝ) (o : V) (P : Set V) : ℝ :=
  if o ∈ P then charge R P.toFinset o else 0

def late (R : Set V → ℝ) (o : V) (P : Set V) : ℝ :=
  ∑ z ∈ P.toFinset with o < z, charge R P.toFinset z

theorem early_eq (R : Set V → ℝ) (o : V) (P : Set V) :
    early R o P = R ∅ - R (P ∩ Set.Iio o) := by
  have he : (↑(prior P.toFinset o) : Set V) = P ∩ Set.Iio o := by
    ext z
    simp [prior]
  rw [early, before_telescope, he]

theorem weighted_split (R w : Set V → ℝ) (o : V) :
    (∑ P, w P * early R o P) + (∑ P, w P * middle R o P) + (∑ P, w P * late R o P)
      = ∑ P, w P * (R ∅ - R P) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun P _ => ?_
  rw [← mul_add, ← mul_add]
  congr 1
  simpa [early, middle, late] using split_telescope R P.toFinset o

end Order

section Exchange

variable {V : Type*} [Fintype V]

/-- The terminal weight includes its full-graph denominator. -/
def row (R : Set V → V → V → ℝ) (h : V → ℝ) (a : V) (P : Set V) : ℝ :=
  ∑ y, h y * R P a y

/-- Supplemented component mass with one terminal weighted. -/
def arm (W : V → V → Set V → ℝ) (h : V → ℝ) (a : V) (L : Set V) : ℝ :=
  ∑ z, h z * W a z L

/-- Two weighted terminals and a required visit to the marked site. -/
def marked (W : V → V → Set V → ℝ) (h : V → ℝ) (o : V) (P : Set V) : ℝ :=
  ∑ x, ∑ y, h x * h y * (if o ∈ P then W x y P else 0)

variable (R : Set V → V → V → ℝ) (W : V → V → Set V → ℝ)

theorem arm_sum (h : V → ℝ) (a : V) (hsum : ∀ x y, ∑ L, W x y L = R ∅ x y) :
    ∑ L, arm W h a L = row R h a ∅ := by
  unfold arm row
  rw [sum_comm]
  simp_rw [← mul_sum, hsum]

theorem marked_sum (h : V → ℝ) (o : V)
    (hsymm : ∀ P x y, R P x y = R P y x)
    (hvisit : ∀ x y z, (∑ P, if z ∈ P then W x y P else 0) = R ∅ x z * R ∅ z y) :
    ∑ P, marked W h o P = row R h o ∅ ^ 2 := by
  unfold marked row
  rw [sum_comm, pow_two, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, hvisit, hsymm ∅ x o]
  ring

private theorem outer_sum (f : Set V → V → V → V → ℝ) :
    (∑ P, ∑ x, ∑ y, ∑ z, f P x y z) = ∑ x, ∑ y, ∑ z, ∑ P, f P x y z := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_comm

/-- Sum the two component exposures with three fixed terminal weights.
The remaining row on the right is squared, even when the weights are
unnormalised. -/
theorem summed_exchange (h k : V → ℝ) (o a : V)
    (hsymm : ∀ P x y, R P x y = R P y x)
    (hexchange : ∀ x y b z v,
      (∑ P, (if v ∈ P then W x y P else 0) * R P b z) =
        ∑ L, W b z L * R L x v * R L v y) :
    (∑ P, marked W h o P * row R k a P) = ∑ L, arm W k a L * row R h o L ^ 2 := by
  calc
    _ = ∑ P, ∑ x, ∑ y, ∑ z,
        h x * h y * k z * ((if o ∈ P then W x y P else 0) * R P a z) := by
      unfold marked row
      simp_rw [sum_mul, mul_sum]
      refine sum_congr rfl fun P _ => sum_congr rfl fun x _ =>
        sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      ring
    _ = ∑ L, ∑ x, ∑ y, ∑ z, h x * h y * k z * (W a z L * R L x o * R L o y) := by
      rw [outer_sum, outer_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      rw [← mul_sum, ← mul_sum, hexchange]
    _ = _ := by
      unfold arm row
      refine sum_congr rfl fun L _ => ?_
      rw [pow_two, mul_comm (∑ z, k z * W a z L), mul_assoc, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [hsymm L x o]
      ring

/-- Deletion response averaged against an independent supplemented arm. -/
def encounter (h k : V → ℝ) (o a : V) : ℝ :=
  ∑ L, arm W k a L * (row R h o ∅ - row R h o L)

/-- The same deficit squared before averaging over the deleted component. -/
def squareLoss (h k : V → ℝ) (o a : V) : ℝ :=
  ∑ L, arm W k a L * (row R h o ∅ - row R h o L) ^ 2

/-- Algebraic form with the full mass of the row at the mark kept explicit. -/
theorem loss_identity (h k : V → ℝ) (o a : V)
    (hmarked : ∑ P, marked W h o P = row R h o ∅ ^ 2)
    (harm : ∑ L, arm W k a L = row R k a ∅)
    (hex : (∑ P, marked W h o P * row R k a P) = ∑ L, arm W k a L * row R h o L ^ 2) :
    (∑ P, marked W h o P * (row R k a ∅ - row R k a P)) =
      2 * row R h o ∅ * encounter R W h k o a - squareLoss R W h k o a := by
  simp_rw [mul_sub, sum_sub_distrib]
  rw [← sum_mul, hmarked, hex, ← harm, mul_sum, ← sum_sub_distrib]
  unfold encounter squareLoss
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun L _ => ?_
  ring


/-- Endpoint sum with no change to either terminal weight on a reduced graph. -/
def pairSum (I : V → V → V → V → ℝ) (h k : V → ℝ) (a b : V) : ℝ :=
  ∑ x, ∑ y, h x * k y * I a x b y

theorem encounter_eq (h k : V → ℝ) (o a : V) (I : V → V → V → V → ℝ)
    (hsum : ∀ x y, ∑ L, W x y L = R ∅ x y)
    (hex : ∀ p x q y, I p x q y + ∑ L, W p x L * R L q y = R ∅ p x * R ∅ q y) :
    encounter R W h k o a = pairSum I k h a o := by
  calc
    _ = ∑ L, ∑ z, ∑ x, k z * h x * (W a z L * (R ∅ o x - R L o x)) := by
      unfold encounter arm row
      refine sum_congr rfl fun L _ => ?_
      rw [← sum_sub_distrib, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      ring
    _ = _ := by
      unfold pairSum
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum]
      congr 1
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hsum]
      exact (sub_eq_of_eq_add (hex a z o x).symm)

theorem pairSum_add (I D : V → V → V → V → ℝ) (h k : V → ℝ) (a b : V) (S : Set V)
    (hadd : ∀ x y, I a x b y + D a x b y = R S a x * R S b y) :
    pairSum I h k a b + pairSum D h k a b = row R h a S * row R k b S := by
  unfold pairSum row
  rw [← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_add, hadd]
  ring

end Exchange

/-- Separate upper errors for the two parts. The opposite upper error
controls the lower bound for each part. A lower bound for the total
suffices, so the interaction error is one-sided here. -/
theorem two_sided {A M C I S p εA εM εC εI εS : ℝ}
    (htotal : A + M + C = 2 * I - S)
    (ha : A ≤ p + εA) (hm : M ≤ εM) (hc : C ≤ p + εC)
    (hi : p - εI ≤ I) (hs : S ≤ εS) :
    (p - (2 * εI + εS + εM + εC) ≤ A ∧ A ≤ p + εA) ∧
      (p - (2 * εI + εS + εM + εA) ≤ C ∧ C ≤ p + εC) := by
  exact ⟨⟨by linarith only [htotal, hm, hc, hi, hs], ha⟩,
    ⟨by linarith only [htotal, ha, hm, hi, hs], hc⟩⟩

/-- Error ledger for the mean remaining disconnection mass. The product
term is the mean of the product of the two deficits, not a product of
means. The encounter loss may be due to the same deleted graph. -/
theorem three_costs {A B AB I J p εA εB εAB εI : ℝ}
    (hJ : J = 1 - A - B + AB - I)
    (ha : |A - p| ≤ εA) (hb : |B - p| ≤ εB)
    (hab : |AB| ≤ εAB) (hi : |I - p| ≤ εI) :
    |J - (1 - 3*p)| ≤ εA + εB + εAB + εI := by
  rw [abs_le] at ha hb hab hi ⊢
  constructor <;> linarith

/-- A finite weighted sum need not be normalised. -/
def integral {α : Type*} [Fintype α] (w f : α → ℝ) : ℝ := ∑ P, w P * f P

theorem mean_identity {α : Type*} [Fintype α] (w r s I J : α → ℝ)
    (hw : ∑ P, w P = 1) (hadd : ∀ P, I P + J P = r P * s P) :
    integral w J = 1 - integral w (fun P => 1 - r P) - integral w (fun P => 1 - s P) +
      integral w (fun P => (1 - r P) * (1 - s P)) - integral w I := by
  unfold integral
  conv_rhs => lhs; lhs; lhs; lhs; rw [← hw]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun P _ => ?_
  have he : J P = r P * s P - I P := eq_sub_of_add_eq' (hadd P)
  rw [he]
  ring

/-- Averaging comes before taking the absolute value. The fourth input
is the encounter on the depleted graph under the very same averaging. -/
theorem mean_three {α : Type*} [Fintype α] (w r s I J : α → ℝ)
    (hw : ∑ P, w P = 1) (hadd : ∀ P, I P + J P = r P * s P)
    {p εA εB εAB εI : ℝ}
    (ha : |integral w (fun P => 1 - r P) - p| ≤ εA)
    (hb : |integral w (fun P => 1 - s P) - p| ≤ εB)
    (hab : |integral w (fun P => (1 - r P) * (1 - s P))| ≤ εAB)
    (hi : |integral w I - p| ≤ εI) :
    |integral w J - (1 - 3*p)| ≤ εA + εB + εAB + εI :=
  three_costs (mean_identity w r s I J hw hadd) ha hb hab hi

section OrderedIdentity

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- This implication isolates exactly the finite identities used in the
ordered comparison. All five hypotheses are discharged below for currents. -/
theorem ordered_identity (R : Set V → V → V → ℝ) (W : V → V → Set V → ℝ)
    (I : V → V → V → V → ℝ) (h k : V → ℝ) (o a : V)
    (hsymm : ∀ P x y, R P x y = R P y x)
    (hsum : ∀ x y, ∑ L, W x y L = R ∅ x y)
    (hvisit : ∀ x y z, (∑ P, if z ∈ P then W x y P else 0) = R ∅ x z * R ∅ z y)
    (hex : ∀ p x q y, I p x q y + ∑ L, W p x L * R L q y = R ∅ p x * R ∅ q y)
    (hmark : ∀ x y b z v,
      (∑ P, (if v ∈ P then W x y P else 0) * R P b z) =
        ∑ L, W b z L * R L x v * R L v y) :
    integral (marked W h o) (early (row R k a) o) +
    integral (marked W h o) (middle (row R k a) o) +
    integral (marked W h o) (late (row R k a) o) =
      2 * row R h o ∅ * pairSum I k h a o - squareLoss R W h k o a := by
  unfold integral
  rw [weighted_split, ← encounter_eq R W h k o a I hsum hex]
  exact loss_identity R W h k o a (marked_sum R W h o hsymm hvisit)
    (arm_sum R W k a hsum) (summed_exchange R W h k o a hsymm hmark)

end OrderedIdentity

section Current

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ)

/-- Consistency with the current terminal integral, including the
deleted-endpoint mask and the unchanged external denominator. -/
theorem row_eq_terminalRow (h : V → ℝ) (a : V) (S : Set V) :
    row (remaining G J) h a S = terminalRow G (eraseSites G S J) S a h := by
  rw [terminalRow_remaining, tsum_fintype]
  rfl

/-- The finite model with the same row weight before and after every deletion. -/
theorem row_antitone (h : V → ℝ) (a : V) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    Antitone (row (remaining G J) h a) := by
  intro S T hST
  exact sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (remaining_antitone G J a x hJ hST) (hh x)

theorem current_marked_sum (h : V → ℝ) (o : V) :
    ∑ P, marked (clusterMass G J) h o P = row (remaining G J) h o ∅ ^ 2 := by
  refine marked_sum (remaining G J) _ h o (remaining_comm G J) ?_
  intro x y z
  rw [remaining_empty, remaining_empty]
  exact clusterMass_visit G J x y z

theorem current_marked_nonneg (h : V → ℝ) (o : V) (P : Set V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    0 ≤ marked (clusterMass G J) h o P := by
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  refine mul_nonneg (mul_nonneg (hh x) (hh y)) ?_
  split
  · exact clusterMass_nonneg G J x y P hJ
  · exact le_rfl

/-- A visit to o in a supplemented pair switches to two arms from o,
preserving the entire uncoloured component, including its exposed set. -/
theorem current_marked_cluster (x y o : V) (P : Set V) :
    (if o ∈ P then clusterMass G J x y P else 0) =
      eventMass G J (pair o x) (pair o y) (fun N => cluster G N o = P) := by
  by_cases ho : o ∈ P
  · let F := fun N => if cluster G N o = P then (1 : ℝ) else 0
    have hb (N) : |F N| ≤ 1 := by
      unfold F
      split <;> simp
    have hs := weighted_visit G J x y o F hb
    rw [pair_comm x o] at hs
    rw [if_pos ho, clusterMass, eventMass]
    refine Eq.trans ?_ hs
    refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    by_cases h : Joined G (n+m) x o
    · have he : cluster G (n+m) x = cluster G (n+m) o := by
        ext z
        exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩
      simp [onTotal, F, h, he]
    · have he : cluster G (n+m) x ≠ P := fun he => h (show o ∈ cluster G (n+m) x from he.symm ▸ ho)
      simp [onTotal, h, he]
  · rw [if_neg ho]
    symm
    exact eventMass_zero _ _ _ _ fun n m _ _ h => ho (h ▸ mem_cluster_self G (n+m) o)

/-- Finite version of the common-root representation of the marked
measure μₒ. A free boundary need not give a probability measure. -/
theorem current_marked_rooted (h : V → ℝ) (o : V) (P : Set V) :
    marked (clusterMass G J) h o P =
      ∑ x, ∑ y, h x * h y *
        eventMass G J (pair o x) (pair o y) (fun N => cluster G N o = P) := by
  unfold marked
  simp_rw [current_marked_cluster]

theorem current_response (a x b y : V) (hJ : ∀ e, 0 ≤ J e) :
    interaction G J a x b y =
      ∑ P, clusterMass G J a x P * (remaining G J ∅ b y - remaining G J P b y) := by
  have hx := interaction_add_disconnection G J a x b y
  rw [disconnection_eq_sum G J a x b y hJ] at hx
  simp_rw [remaining_empty, mul_sub, sum_sub_distrib, ← sum_mul, clusterMass_sum G J a x hJ]
  exact eq_sub_of_add_eq hx

/-- A graph obtained by setting incident couplings to zero keeps isolated
vertices. In both terms, discard a designated vertex of the deleted set
even when two labels coincide. -/
def afterDeletion (F : Bonds E V → (E → ℝ) → V → V → V → V → ℝ)
    (S : Set V) (a x b y : V) : ℝ :=
  if (a ∈ S ∨ x ∈ S) ∨ (b ∈ S ∨ y ∈ S) then 0
  else F G (eraseSites G S J) a x b y

theorem deleted_split (h k : V → ℝ) (a b : V) (S : Set V) :
    pairSum (afterDeletion G J interaction S) h k a b +
    pairSum (afterDeletion G J disconnection S) h k a b =
      row (remaining G J) h a S * row (remaining G J) k b S := by
  refine pairSum_add _ _ _ _ _ _ _ _ ?_
  intro x y
  by_cases ha : a ∈ S ∨ x ∈ S
  · simp [afterDeletion, remaining, ha]
  by_cases hb : b ∈ S ∨ y ∈ S
  · simp [afterDeletion, remaining, hb]
  simp only [afterDeletion, remaining, if_neg ha, if_neg hb, if_neg (not_or.mpr ⟨ha,hb⟩)]
  exact interaction_add_disconnection G (eraseSites G S J) a x b y

/-- Coefficient three for a finite weighted system with given error
bounds. The four quantitative premises are separate analytical estimates
in the lattice problem. The same random deletion rule is used throughout. -/
theorem current_three (h k : V → ℝ) (a b : V) (w : Set V → ℝ) (holes : Set V → Set V)
    (hw : ∑ P, w P = 1) {p εA εB εAB εI : ℝ}
    (ha : |integral w (fun P => 1 - row (remaining G J) h a (holes P)) - p| ≤ εA)
    (hb : |integral w (fun P => 1 - row (remaining G J) k b (holes P)) - p| ≤ εB)
    (hab : |integral w (fun P => (1 - row (remaining G J) h a (holes P)) *
      (1 - row (remaining G J) k b (holes P)))| ≤ εAB)
    (hi : |integral w (fun P =>
      pairSum (afterDeletion G J interaction (holes P)) h k a b) - p| ≤ εI) :
    |integral w (fun P => pairSum (afterDeletion G J disconnection (holes P)) h k a b) -
      (1 - 3*p)| ≤ εA + εB + εAB + εI :=
  mean_three w _ _ _ _ hw (fun P => deleted_split G J h k a b (holes P)) ha hb hab hi

end Current

section CurrentOrder

variable {E V : Type*} [Fintype E] [Fintype V] [LinearOrder V]
variable (G : Bonds E V) (J : E → ℝ)

theorem current_charge_nonneg (h : V → ℝ) (a z : V) (P : Finset V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    0 ≤ charge (row (remaining G J) h a) P z :=
  charge_nonneg _ (row_antitone G J h a hJ hh) P z

/-- Finite ordered identity in eq:finiteordered. The full row at the mark
may have mass different from one, including at a free boundary. Every
designated endpoint is tested before its binary source sum is formed. -/
theorem current_ordered (h k : V → ℝ) (o a : V) (hJ : ∀ e, 0 ≤ J e) :
    integral (marked (clusterMass G J) h o) (early (row (remaining G J) k a) o) +
    integral (marked (clusterMass G J) h o) (middle (row (remaining G J) k a) o) +
    integral (marked (clusterMass G J) h o) (late (row (remaining G J) k a) o) =
      2 * row (remaining G J) h o ∅ * pairSum (interaction G J) k h a o -
        squareLoss (remaining G J) (clusterMass G J) h k o a := by
  refine ordered_identity _ _ _ h k o a (remaining_comm G J) ?_ ?_ ?_ ?_
  · intro x y
    rw [remaining_empty]
    exact clusterMass_sum G J x y hJ
  · intro x y z
    rw [remaining_empty, remaining_empty]
    exact clusterMass_visit G J x y z
  · intro p x q y
    rw [remaining_empty, remaining_empty, ← disconnection_eq_sum G J p x q y hJ]
    exact interaction_add_disconnection G J p x q y
  · exact fun x y b z v => marked_exchange G J x y b z v hJ

/-- Fixed-label finite precursor of eq:commonshift. The two arms on
the right have the same initial site z. The charge still uses the
original deletion order. No small correlation is divided out. -/
theorem current_contact (a x b y : V) (hJ : ∀ e, 0 ≤ J e) :
    interaction G J a x b y =
      ∑ z, ∑ P : Set V,
        eventMass G J (pair z a) (pair z x) (fun N => cluster G N z = P) *
        charge (fun S => remaining G J S b y) P.toFinset z := by
  let R := fun S => remaining G J S b y
  rw [current_response G J a x b y hJ, sum_comm]
  refine sum_congr rfl fun P _ => ?_
  have hp : remaining G J ∅ b y - remaining G J P b y =
      ∑ z ∈ P.toFinset, charge R P.toFinset z := by
    simpa only [Set.coe_toFinset] using (telescope R P.toFinset).symm
  have he : univ.filter (fun z => z ∈ P) = P.toFinset := by
    ext z
    simp
  rw [hp, mul_sum]
  simp_rw [← current_marked_cluster, ite_mul, zero_mul]
  rw [← sum_filter, he]

theorem current_contact_bounds (b y z : V) (P : Finset V) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ charge (fun S => remaining G J S b y) P z ∧
    charge (fun S => remaining G J S b y) P z ≤
      correlation G J (pair b z) * correlation G J (pair z y) := by
  refine ⟨charge_nonneg _ (remaining_antitone G J b y hJ) P z, ?_⟩
  rw [charge, Finset.coe_insert]
  exact remaining_insert_le G J _ b y z hJ

theorem current_charge_le (k : V → ℝ) (a z : V) (P : Finset V)
    (hJ : ∀ e, 0 ≤ J e) (hk : ∀ x, 0 ≤ k x) :
    charge (row (remaining G J) k a) P z ≤
      correlation G J (pair a z) * row (remaining G J) k z ∅ := by
  rw [charge, Finset.coe_insert]
  unfold row
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub, remaining_empty, mul_left_comm (correlation G J (pair a z))]
  exact mul_le_mul_of_nonneg_left (remaining_insert_le G J _ a x z hJ) (hk x)

theorem current_middle_le (h k : V → ℝ) (o a : V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) :
    integral (marked (clusterMass G J) h o) (middle (row (remaining G J) k a) o) ≤
      row (remaining G J) h o ∅ ^ 2 *
        (correlation G J (pair a o) * row (remaining G J) k o ∅) := by
  rw [← current_marked_sum, sum_mul]
  refine sum_le_sum fun P _ => mul_le_mul_of_nonneg_left ?_
    (current_marked_nonneg G J h o P hJ hh)
  have hle := current_charge_le G J k a o P.toFinset hJ hk
  unfold middle
  split
  · exact hle
  · exact (current_charge_nonneg G J k a o P.toFinset hJ hk).trans hle

/-- Both ordered lower bounds in the same finite model. Neither upper
bound is inferred from symmetry of the other one. The full weight at
the central mark remains explicit in the error. -/
theorem current_two_sided (h k : V → ℝ) (o a : V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x)
    {p εA εC εI εS : ℝ}
    (ha : integral (marked (clusterMass G J) h o)
      (early (row (remaining G J) k a) o) ≤ p + εA)
    (hc : integral (marked (clusterMass G J) h o)
      (late (row (remaining G J) k a) o) ≤ p + εC)
    (hi : p - εI ≤ row (remaining G J) h o ∅ * pairSum (interaction G J) k h a o)
    (hs : squareLoss (remaining G J) (clusterMass G J) h k o a ≤ εS) :
    let m := row (remaining G J) h o ∅ ^ 2 *
      (correlation G J (pair a o) * row (remaining G J) k o ∅)
    let A := integral (marked (clusterMass G J) h o) (early (row (remaining G J) k a) o)
    let C := integral (marked (clusterMass G J) h o) (late (row (remaining G J) k a) o)
    (p - (2 * εI + εS + m + εC) ≤ A ∧ A ≤ p + εA) ∧
    (p - (2 * εI + εS + m + εA) ≤ C ∧ C ≤ p + εC) := by
  have hx := current_ordered G J h k o a hJ
  rw [mul_assoc] at hx
  exact two_sided hx ha (current_middle_le G J h k o a hJ hh hk) hc hi hs

end CurrentOrder

end
end IsingCurrent.Ordered
