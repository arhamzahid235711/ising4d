import Ising4D.formal.Ordered
import Ising4D.formal.ClusterExchange

/-!
# Three disjoint component exposures

The kernel at a deleted set S assigns the unnormalised weight of each
component in the surviving graph. Applying the kernel deletes that component
as well. Pairwise exchanges suffice for the triple calculation.

The first section records finite-sum implications. The current section uses
actual factorial weights and the same terminal weights on each domain.
-/

namespace IsingCurrent.Triple

open Finset Ordered
open scoped Classical
noncomputable section

section Kernels

variable {V : Type*} [Fintype V]

abbrev Kernel (V : Type*) := Set V → Set V → ℝ

def Exchange (A B : Kernel V) : Prop :=
  ∀ S K L, A S K * B (S ∪ K) L = B S L * A (S ∪ L) K

def expose (A : Kernel V) (f : Set V → ℝ) (S : Set V) : ℝ :=
  ∑ K, A S K * f (S ∪ K)

theorem expose_empty (A : Kernel V) (f : Set V → ℝ) :
    expose A f ∅ = integral (A ∅) f := by
  simp [expose, integral]

theorem expose_comm {A B : Kernel V} (hex : Exchange A B) (f : Set V → ℝ) :
    expose A (expose B f) = expose B (expose A f) := by
  ext S
  unfold expose
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun L _ => sum_congr rfl fun K _ => ?_
  rw [hex S K L, Set.union_assoc S K L, Set.union_comm K L, Set.union_assoc S L K]

theorem expose_three {U A B : Kernel V} {D f : Set V → ℝ}
    (hA : Exchange U A) (hB : Exchange U B)
    (hD : D = expose A (expose B (fun _ => 1)))
    (hu : ∀ S, ∑ K, U S K = f S) :
    integral (U ∅) D = expose A (expose B f) ∅ := by
  have ht : expose U (fun _ => 1) = f := by
    funext S
    simp [expose, hu]
  rw [← expose_empty, hD, expose_comm hA, expose_comm hB, ht]

/-- The marked component uses two weighted endpoints and a prescribed
visit. The ordinary third arm uses only one weighted endpoint.
Expanding the square appears after commuting the exposures. -/
theorem square_transfer {M U A B : Kernel V} {D r : Set V → ℝ}
    (hma : Exchange M A) (hmb : Exchange M B) (hua : Exchange U A) (hub : Exchange U B)
    (hD : D = expose A (expose B (fun _ => 1)))
    (hm : ∀ S, ∑ K, M S K = r S ^ 2) (hu : ∀ S, ∑ K, U S K = r S) :
    integral (M ∅) D = 2 * r ∅ * integral (U ∅) D - r ∅ ^ 2 * D ∅ +
      expose A (expose B (fun S => (r ∅ - r S) ^ 2)) ∅ := by
  rw [expose_three (f := fun S => r S ^ 2) hma hmb hD hm, expose_three hua hub hD hu, hD]
  unfold expose
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun K _ => ?_
  simp only [← mul_assoc, mul_sum]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun L _ => ?_
  ring

omit [Fintype V] in
theorem Exchange.symm {A B : Kernel V} (h : Exchange A B) : Exchange B A :=
  fun S K L => (h S L K).symm

omit [Fintype V] in
theorem exchange_filter {A B : Kernel V} (h : Exchange A B) (o : V) :
    Exchange (fun S K => if o ∈ K then A S K else 0) B := by
  intro S K L
  by_cases ho : o ∈ K
  · simp only [if_pos ho, h S K L]
  · simp [ho]

omit [Fintype V] in
theorem exchange_sum {α : Type*} [Fintype α] (A : α → Kernel V) {B : Kernel V}
    (h : ∀ i, Exchange (A i) B) (w : α → ℝ) :
    Exchange (fun S K => ∑ i, w i * A i S K) B := by
  intro S K L
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, h i S K L]
  ring

abbrev Component (V : Type*) := Set V → V → V → Set V → ℝ

def source (W : Component V) (h : V → ℝ) (a : V) : Kernel V :=
  fun S => arm (W S) h a

def visit (W : Component V) (h : V → ℝ) (o : V) : Kernel V :=
  fun S => marked (W S) h o

def ComponentExchange (W : Component V) : Prop :=
  ∀ a x b y, Exchange (fun S => W S a x) (fun S => W S b y)

variable (W : Component V) (R : Set V → V → V → ℝ)

theorem exchange_source (hW : ComponentExchange W) (h k : V → ℝ) (a b : V) :
    Exchange (source W h a) (source W k b) := by
  refine exchange_sum (fun x S => W S a x) ?_ h
  intro x
  apply Exchange.symm
  exact exchange_sum (fun y S => W S b y) (fun y => hW b y a x) k

theorem exchange_visit (hW : ComponentExchange W) (h k : V → ℝ) (o b : V) :
    Exchange (visit W h o) (source W k b) := by
  apply Exchange.symm
  refine exchange_sum (fun z S => W S b z) ?_ k
  intro z
  apply Exchange.symm
  intro S K L
  unfold visit marked
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  exact exchange_sum
    (fun y S K => if o ∈ K then W S x y K else 0)
    (fun y => exchange_filter (hW x y b z) o) (fun y => h x * h y) S K L

theorem source_mass (hsum : ∀ S x y, ∑ K, W S x y K = R S x y)
    (h : V → ℝ) (a : V) (S : Set V) :
    ∑ K, source W h a S K = row R h a S :=
  arm_sum (fun _ => R S) (W S) h a (hsum S)

theorem visit_mass (hsymm : ∀ S x y, R S x y = R S y x)
    (hvisit : ∀ S x y z, (∑ P, if z ∈ P then W S x y P else 0) = R S x z * R S z y)
    (h : V → ℝ) (o : V) (S : Set V) :
    ∑ P, visit W h o S P = row R h o S ^ 2 :=
  marked_sum (fun _ => R S) (W S) h o (fun _ => hsymm S) (hvisit S)

theorem two_sources (hsum : ∀ S x y, ∑ K, W S x y K = R S x y)
    (D : Set V → V → V → V → V → ℝ)
    (hex : ∀ S a x b y, D S a x b y = ∑ K, W S a x K * R (S ∪ K) b y)
    (h k : V → ℝ) (a b : V) :
    (fun S => pairSum (D S) h k a b) =
      expose (source W h a) (expose (source W k b) (fun _ => 1)) := by
  have ht : expose (source W k b) (fun _ => 1) = row R k b := by
    funext S
    simp [expose, source_mass W R hsum]
  rw [ht]
  funext S
  unfold pairSum source arm expose row
  simp_rw [hex, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun K _ => ?_
  ring

/-- Finite transfer under an abstract component exchange and the three
row identities. The square is taken before averaging over the two
disjoint components. -/
theorem component_transfer (D : Set V → V → V → V → V → ℝ)
    (hW : ComponentExchange W) (hsymm : ∀ S x y, R S x y = R S y x)
    (hsum : ∀ S x y, ∑ K, W S x y K = R S x y)
    (hvisit : ∀ S x y z, (∑ P, if z ∈ P then W S x y P else 0) = R S x z * R S z y)
    (hex : ∀ S a x b y, D S a x b y = ∑ K, W S a x K * R (S ∪ K) b y)
    (h k l : V → ℝ) (o a b : V) :
    integral (marked (W ∅) h o) (fun S => pairSum (D S) k l a b) =
      2 * row R h o ∅ * integral (arm (W ∅) h o) (fun S => pairSum (D S) k l a b) -
      row R h o ∅ ^ 2 * pairSum (D ∅) k l a b +
      expose (source W k a) (expose (source W l b) (fun S =>
        (row R h o ∅ - row R h o S) ^ 2)) ∅ :=
  square_transfer (M := visit W h o) (U := source W h o)
    (A := source W k a) (B := source W l b)
    (r := row R h o) (D := fun S => pairSum (D S) k l a b)
    (exchange_visit W hW h k o a) (exchange_visit W hW h l o b)
    (exchange_source W hW h k o a) (exchange_source W hW h l o b)
    (two_sources W R hsum D hex k l a b) (visit_mass W R hsymm hvisit h o)
    (source_mass W R hsum h o)

/-- General row-mass version of the joint error in eq:palmtriple. -/
def jointError (p q I : Set V → ℝ) (S : Set V) : ℝ :=
  (p ∅ - p S) * (q ∅ - q S) + (I ∅ - I S)

theorem joint_integral (w p q I D : Set V → ℝ) (hid : ∀ S, I S + D S = p S * q S) :
    integral w (jointError p q I) =
      integral w D + (2 * p ∅ * q ∅ - D ∅) * (∑ S, w S) -
      q ∅ * integral w p - p ∅ * integral w q := by
  unfold integral
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [jointError, eq_sub_of_add_eq (hid S), eq_sub_of_add_eq (hid ∅)]
  ring

theorem one_source {M A : Kernel V} (hm : Exchange M A)
    {p r : Set V → ℝ} (hs : ∀ S, ∑ K, A S K = p S) (ht : ∀ S, ∑ K, M S K = r S) :
    integral (M ∅) p = expose A r ∅ := by
  have hx : ∀ (K : Kernel V) (f : Set V → ℝ), (∀ S, ∑ x, K S x = f S) →
      expose K (fun _ => 1) = f := by
    intro K f h
    funext S
    simp [expose, h]
  rw [← expose_empty, ← hx A p hs, expose_comm hm, hx M r ht]

theorem square_transfer_one {M U A : Kernel V} {p r : Set V → ℝ}
    (hma : Exchange M A) (hua : Exchange U A)
    (ha : ∀ S, ∑ K, A S K = p S)
    (hm : ∀ S, ∑ K, M S K = r S ^ 2) (hu : ∀ S, ∑ K, U S K = r S) :
    integral (M ∅) p = 2 * r ∅ * integral (U ∅) p - r ∅ ^ 2 * p ∅ +
      expose A (fun S => (r ∅ - r S) ^ 2) ∅ := by
  rw [one_source (r := fun S => r S ^ 2) hma ha hm, one_source hua ha hu, ← ha ∅]
  unfold expose
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun K _ => ?_
  ring

/-- Exact transfer of the sum of both errors. No normalisation or
inequality for a depleted interaction is used in this identity. -/
theorem joint_transfer {M U A B : Kernel V} {p q D r I : Set V → ℝ}
    (hma : Exchange M A) (hmb : Exchange M B) (hua : Exchange U A) (hub : Exchange U B)
    (hD : D = expose A (expose B (fun _ => 1)))
    (hid : ∀ S, I S + D S = p S * q S)
    (hm : ∀ S, ∑ K, M S K = r S ^ 2) (hu : ∀ S, ∑ K, U S K = r S)
    (ha : ∀ S, ∑ K, A S K = p S) (hb : ∀ S, ∑ K, B S K = q S) :
    integral (M ∅) (jointError p q I) +
      q ∅ * expose A (fun S => (r ∅ - r S) ^ 2) ∅ +
      p ∅ * expose B (fun S => (r ∅ - r S) ^ 2) ∅ =
    2 * r ∅ * integral (U ∅) (jointError p q I) +
      expose A (expose B (fun S => (r ∅ - r S) ^ 2)) ∅ := by
  rw [joint_integral _ p q I D hid, joint_integral _ p q I D hid,
    square_transfer hma hmb hua hub hD hm hu,
    square_transfer_one hma hua ha hm hu, square_transfer_one hmb hub hb hm hu,
    hm ∅, hu ∅]
  ring

end Kernels

section Current

variable {E V : Type*} [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ)

/-- If exactly one terminal lies in the deleted set, even the raw pair
correlation on the isolated-vertex graph vanishes. This is distinct
from the convention for a repeated deleted terminal. -/
theorem correlation_isolated (S : Set V) (x z : V) (hx : x ∉ S) (hz : z ∈ S) :
    correlation G (eraseSites G S J) (pair x z) = 0 := by
  have hnone (n : Counts E) : mass G (eraseSites G S J) (pair x z) n = 0 := by
    by_contra h
    obtain ⟨hb,hs⟩ := mass_supported G _ _ n h
    have hzero : G.boundary n z = 0 := by
      unfold Bonds.boundary
      refine sum_eq_zero fun e he => ?_
      have ht : incident G S e := by
        rcases (G.mem_inc z e).mp he with hu | hu
        · exact .inl (hu ▸ hz)
        · exact .inr (hu ▸ hz)
      rw [hs e (by simp [eraseSites, eraseBonds, replaceOn, ht])]
      simp
    have hxz : z ≠ x := fun he => hx (he ▸ hz)
    rw [hb] at hzero
    simp [pair, site, hxz] at hzero
  simp [correlation, Z, hnone]

theorem depleted_union (S K L : Set V) (a b : V) (hab : ¬(a ∈ S ∨ b ∈ S)) :
    depletedMass G (eraseSites G S J) K a b L = depletedMass G J (S ∪ K) a b L := by
  simp [depletedMass, eraseSites_twice, (not_or.mp hab).1, (not_or.mp hab).2]

variable [Fintype V]

theorem depleted_sum (hJ : ∀ e, 0 ≤ J e) (S : Set V) (x y : V) :
    ∑ K, depletedMass G J S x y K = remaining G J S x y := by
  by_cases h : x ∈ S ∨ y ∈ S
  · simp [depletedMass, remaining, h]
  · simp only [depletedMass, remaining, if_neg h]
    exact clusterMass_sum G _ x y (eraseSites_nonneg G S J hJ)

theorem depleted_visit (S : Set V) (x y z : V) :
    (∑ P, if z ∈ P then depletedMass G J S x y P else 0) =
      remaining G J S x z * remaining G J S z y := by
  by_cases h : x ∈ S ∨ y ∈ S
  · simp only [depletedMass, if_pos h, ite_self, sum_const_zero]
    rcases h with hx | hy
    · simp [remaining, hx]
    · simp [remaining, hy]
  simp only [depletedMass, if_neg h]
  rw [clusterMass_visit]
  by_cases hz : z ∈ S
  · simp [remaining, hz, correlation_isolated G J S x z (not_or.mp h).1 hz]
  · simp [remaining, hz, (not_or.mp h).1, (not_or.mp h).2]

theorem depleted_disconnection (hJ : ∀ e, 0 ≤ J e) (S : Set V) (a x b y : V) :
    afterDeletion G J disconnection S a x b y =
      ∑ K, depletedMass G J S a x K * remaining G J (S ∪ K) b y := by
  by_cases ha : a ∈ S ∨ x ∈ S
  · simp [afterDeletion, depletedMass, ha]
  by_cases hb : b ∈ S ∨ y ∈ S
  · simp only [afterDeletion, if_pos (Or.inr hb)]
    symm
    apply sum_eq_zero
    intro K _
    have h : b ∈ S ∪ K ∨ y ∈ S ∪ K := hb.imp Or.inl Or.inl
    rw [remaining_of_deleted _ _ _ _ _ h, mul_zero]
  simp only [afterDeletion, if_neg (not_or.mpr ⟨ha,hb⟩), depletedMass, if_neg ha]
  rw [disconnection_eq_sum G _ a x b y (eraseSites_nonneg G S J hJ)]
  exact sum_congr rfl fun K _ => congrArg _ (remaining_union G J S K b y hb).symm

/-- Pair exchange is valid with any pre-existing holes and arbitrary
coincidences. In particular it can be used after the first exposure. -/
theorem depleted_exchange (hJ : ∀ e, 0 ≤ J e) :
    ComponentExchange (depletedMass G J) := by
  intro a x b y S K L
  dsimp only
  by_cases ha : a ∈ S ∨ x ∈ S
  · have ha' : a ∈ S ∪ L ∨ x ∈ S ∪ L := ha.imp Or.inl Or.inl
    simp only [depletedMass, if_pos ha, if_pos ha', zero_mul, mul_zero]
  by_cases hb : b ∈ S ∨ y ∈ S
  · have hb' : b ∈ S ∪ K ∨ y ∈ S ∪ K := hb.imp Or.inl Or.inl
    simp only [depletedMass, if_pos hb, if_pos hb', zero_mul, mul_zero]
  rw [← depleted_union G J S K L b y hb, ← depleted_union G J S L K a x ha]
  have left : depletedMass G J S a x K = clusterMass G (eraseSites G S J) a x K :=
    if_neg ha
  have right : depletedMass G J S b y L = clusterMass G (eraseSites G S J) b y L :=
    if_neg hb
  rw [left, right]
  exact cluster_exchange G _ a x b y K L (eraseSites_nonneg G S J hJ)

omit [Fintype V] in
theorem depleted_empty :
    depletedMass G J ∅ = clusterMass G J := by
  funext a x K
  simp [depletedMass]

omit [Fintype E] [DecidableEq V] [Fintype V] in
theorem after_empty (F : Bonds E V → (E → ℝ) → V → V → V → V → ℝ) :
    afterDeletion G J F ∅ = F G J := by
  funext a x b y
  simp [afterDeletion]

/-- The finite arbitrary-mass formula after eq:palmtriple. All sums use
the prescribed weights, including on the graph remaining after two
successive component deletions. The formula also covers a zero row. -/
theorem current_transfer (h k l : V → ℝ) (o a b : V) (hJ : ∀ e, 0 ≤ J e) :
    let D := fun S => pairSum (afterDeletion G J disconnection S) k l a b
    let r := row (remaining G J) h o
    integral (marked (clusterMass G J) h o) D =
      2 * r ∅ * integral (arm (clusterMass G J) h o) D -
      r ∅ ^ 2 * pairSum (disconnection G J) k l a b +
      expose (source (depletedMass G J) k a) (expose (source (depletedMass G J) l b)
        (fun S => (r ∅ - r S) ^ 2)) ∅ := by
  have hx := component_transfer (depletedMass G J) (remaining G J)
    (afterDeletion G J disconnection) (depleted_exchange G J hJ)
    (remaining_comm G J) (depleted_sum G J hJ) (depleted_visit G J)
    (depleted_disconnection G J hJ) h k l o a b
  rw [depleted_empty, after_empty] at hx
  exact hx

/-- Eq. (palmtriple) including the row factors needed in finite boxes.
For unit full rows this is the displayed identity of the paper.
No simultaneous-hit estimate and no asymptotic input is assumed. -/
theorem current_joint (h k l : V → ℝ) (o a b : V) (hJ : ∀ e, 0 ≤ J e) :
    let r := row (remaining G J) h o
    let p := row (remaining G J) k a
    let q := row (remaining G J) l b
    let I := fun S => pairSum (afterDeletion G J interaction S) k l a b
    let A := source (depletedMass G J) k a
    let B := source (depletedMass G J) l b
    let s := fun S => (r ∅ - r S) ^ 2
    integral (marked (clusterMass G J) h o) (jointError p q I) +
      q ∅ * expose A s ∅ + p ∅ * expose B s ∅ =
    2 * r ∅ * integral (arm (clusterMass G J) h o) (jointError p q I) +
      expose A (expose B s) ∅ := by
  let W := depletedMass G J
  let R := remaining G J
  have he := depleted_exchange G J hJ
  have hs := depleted_sum G J hJ
  have hx := joint_transfer (M := visit W h o) (U := source W h o)
    (A := source W k a) (B := source W l b)
    (p := row R k a) (q := row R l b) (r := row R h o)
    (D := fun S => pairSum (afterDeletion G J disconnection S) k l a b)
    (I := fun S => pairSum (afterDeletion G J interaction S) k l a b)
    (exchange_visit W he h k o a) (exchange_visit W he h l o b)
    (exchange_source W he h k o a) (exchange_source W he h l o b)
    (two_sources W R hs _ (depleted_disconnection G J hJ) k l a b)
    (deleted_split G J k l a b)
    (visit_mass W R (remaining_comm G J) (depleted_visit G J) h o)
    (source_mass W R hs h o) (source_mass W R hs k a) (source_mass W R hs l b)
  have hm : visit W h o ∅ = marked (clusterMass G J) h o := by
    simp only [visit, W, depleted_empty]
  have hu : source W h o ∅ = arm (clusterMass G J) h o := by
    simp only [source, W, depleted_empty]
  rw [hm, hu] at hx
  exact hx

end Current

end
end IsingCurrent.Triple
