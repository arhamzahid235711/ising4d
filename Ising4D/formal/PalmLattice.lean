import Ising4D.formal.Palm
import Ising4D.formal.Translation
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# First moment of an Ising Palm component

A test at v is a deletion response against a terminal pair v,v.
The two single losses give twice a product of finite rows. Keeping
the product of losses gives the exact correction in eq:palmpair.
-/

namespace IsingCurrent.Palm

open Finset Ordered CurrentSwitch
open scoped Classical
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ) (h : V → ℝ) (o v : V)

/-- The loss on deleting a double-sourceless component at v. -/
def deficit (K : Set V) : ℝ :=
  row (remaining G J) h o ∅ - row (remaining G J) h o K

theorem repeated_interaction (y : V) :
    interaction G J v v o y = correlation G J (pair o v) * correlation G J (pair v y) := by
  rw [interaction, pair_self, eventMass_swap, ← one_visit]
  exact eventMass_congr _ _ _ _ fun _ _ _ _ => ⟨Joins.symm,Joins.symm⟩

theorem mean_deficit (hJ : ∀ e, 0 ≤ J e) :
    (∑ K, clusterMass G J v v K * deficit G J h o K) =
      correlation G J (pair o v) * row (remaining G J) h v ∅ := by
  unfold deficit row
  simp_rw [← sum_sub_distrib, ← mul_sub, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [remaining_empty G J v y, mul_left_comm, ← repeated_interaction, current_response G J v v o y hJ, mul_sum]
  refine sum_congr rfl fun K _ => ?_
  ring

theorem deficit_bounds (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (K : Set V) :
    0 ≤ deficit G J h o K ∧ deficit G J h o K ≤ row (remaining G J) h o ∅ := by
  refine ⟨sub_nonneg.mpr (row_antitone G J h o hJ hh (Set.empty_subset K)), ?_⟩
  exact sub_le_self _ (sum_nonneg fun x _ => mul_nonneg (hh x) (remaining_nonneg _ _ _ _ _ hJ))

/-- Finite eq:palmpair without replacing either full row by one. -/
theorem visit_identity (hJ : ∀ e, 0 ≤ J e) :
    joint (marked (clusterMass G J) h o) v v =
      2 * row (remaining G J) h o ∅ * (correlation G J (pair o v) * row (remaining G J) h v ∅)
      - ∑ K, clusterMass G J v v K * deficit G J h o K ^ 2 := by
  let k : V → ℝ := fun x => if x = v then 1 else 0
  have hk (K) : row (remaining G J) k v K = remaining G J K v v := by
    simp [row,k]
  have hA (K) : arm (clusterMass G J) k v K = clusterMass G J v v K := by
    simp [arm,k]
  have hs (x y : V) : ∑ L, clusterMass G J x y L = remaining G J ∅ x y := by
    rw [remaining_empty, clusterMass_sum G J x y hJ]
  have he := summed_exchange (remaining G J) (clusterMass G J) h k o v
    (remaining_comm G J) (fun x y a z u => marked_exchange G J x y a z u hJ)
  have hx := loss_identity (remaining G J) (clusterMass G J) h k o v
    (current_marked_sum G J h o) (arm_sum _ _ k v hs) he
  simp only [encounter, squareLoss,hA,hk] at hx
  rw [← mean_deficit G J h o v hJ]
  refine Eq.trans ?_ hx
  refine sum_congr rfl fun K _ => ?_
  rw [remaining_self G J ∅ v hJ (by simp)]
  by_cases hv : v ∈ K
  · simp [hv, remaining_of_deleted G J K v v (Or.inl hv)]
  · simp [hv, remaining_self G J K v hJ hv]

/-- Finite eq:meanmeet, including the loss of row mass at a boundary. -/
theorem visit_bounds (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    let a := row (remaining G J) h o ∅ *
      (correlation G J (pair o v) * row (remaining G J) h v ∅)
    a ≤ joint (marked (clusterMass G J) h o) v v ∧
    joint (marked (clusterMass G J) h o) v v ≤ 2*a := by
  dsimp only
  rw [visit_identity _ _ _ _ _ hJ, ← mean_deficit G J h o v hJ]
  have h₁ : 0 ≤ ∑ K, clusterMass G J v v K * deficit G J h o K ^ 2 :=
    sum_nonneg fun K _ => mul_nonneg (clusterMass_nonneg _ _ _ _ _ hJ) (sq_nonneg _)
  have h₂ : (∑ K, clusterMass G J v v K * deficit G J h o K ^ 2) ≤
      row (remaining G J) h o ∅ * ∑ K, clusterMass G J v v K * deficit G J h o K := by
    rw [mul_sum]
    refine sum_le_sum fun K _ => ?_
    rw [mul_left_comm (row _ _ _ _),pow_two]
    obtain ⟨hd,hb⟩ := deficit_bounds G J h o hJ hh K
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hd)
      (clusterMass_nonneg _ _ _ _ _ hJ)
  constructor <;> linarith only [h₁,h₂]

end
end IsingCurrent.Palm

/-!
# Rooted current estimates in finite free subsets of ℤ⁴

The normalisation of each terminal is the infinite susceptibility of
the unit nearest-neighbour model. Its finiteness, expressed as summability
of the spin two-point function, is the only subcritical input here.
-/

namespace IsingLattice

open IsingCurrent IsingCurrent.Ordered IsingCurrent.Palm Finset
open scoped Classical
noncomputable section

def palmWeight (S : Finset Site) (β : ℝ) : S → ℝ := fun _ => 1 / chi β

/-- The unnormalised finite version of the rooted law. -/
def markedVolume (S : Finset Site) (β : ℝ) (o : S) : Set S → ℝ :=
  marked (clusterMass (spinGraph S) (fun _ => β)) (palmWeight S β) o

theorem markedVolume_nonneg (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β)
    (hs : Summable (G β)) (o : S) (K : Set S) : 0 ≤ markedVolume S β o K :=
  current_marked_nonneg _ _ _ _ _ (fun _ => hβ) (fun _ =>
    div_nonneg zero_le_one (zero_le_one.trans (chi_ge_one hβ hs)))

/-- The finite current and free spin normalisations agree. -/
theorem palm_spin_pair (S : Finset Site) (β : ℝ) (x y : S) :
    correlation (spinGraph S) (fun _ => β) (pair x y) =
      finiteCorr S β (pair x.val y.val) := by
  rw [twoPoint_spin S β x y,twoPoint_current]

theorem palm_envelope (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β) (x y : S) :
    correlation (spinGraph S) (fun _ => β) (pair x y) ≤ G β (x.val - y.val) := by
  rw [palm_spin_pair, IsingCurrent.pair_comm x.val y.val, ← freeCorr_pair hβ]
  exact finiteCorr_le _ hβ _

theorem palm_row_le (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) (x : S) :
    row (remaining (spinGraph S) (fun _ => β)) (palmWeight S β) x ∅ ≤ 1 :=
  embedded_row _ _ (fun v : S => v.val) _ (chi β) Subtype.val_injective
    (zero_lt_one.trans_le (chi_ge_one hβ hs)) (G_nonneg hβ) hs.hasSum
    (palm_envelope S hβ) x

theorem markedVolume_mass (S : Finset Site) (β : ℝ) (o : S) :
    ∑ K, markedVolume S β o K =
      row (remaining (spinGraph S) (fun _ => β)) (palmWeight S β) o ∅ ^ 2 :=
  current_marked_sum _ _ _ _

/-- Coordinates relative to the mark. The fallback value outside S
does not appear in counts when the tested box is contained in S. -/
def palmSite (S : Finset Site) (o : S) (p : Site) : S :=
  if h : p + o.val ∈ S then ⟨_,h⟩ else o

theorem palmSite_val (S : Finset Site) (o : S) (p : Site) (hp : p + o.val ∈ S) :
    (palmSite S o p).val = p + o.val := by rw [palmSite, dif_pos hp]

/-- Ordered pairs, including a coincident pair, under two independent
finite rooted components. -/
theorem markedVolume_pair (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β)
    (hs : Summable (G β)) (o p q : S) :
    joint (markedVolume S β o) p q ^ 2 ≤
      diagram (G β (p.val-o.val)) (G β (q.val-o.val)) (G β (p.val-q.val)) := by
  have hh (x : S) : 0 ≤ palmWeight S β x :=
    div_nonneg zero_le_one (zero_le_one.trans (chi_ge_one hβ hs))
  have hr := palm_row_le S hβ hs
  refine le_trans (marked_pair_sq _ _ _ o p q (fun _ => hβ) hh hr) ?_
  have hw (v : S) : correlation (spinGraph S) (fun _ => β) (pair o v) ≤ G β (v.val-o.val) :=
    by rw [IsingCurrent.pair_comm]; exact palm_envelope S hβ v o
  exact diagram_mono (correlation_nonneg _ _ _ (fun _ => hβ))
    (correlation_nonneg _ _ _ (fun _ => hβ)) (correlation_nonneg _ _ _ (fun _ => hβ))
    (hw p) (hw q) (palm_envelope S hβ p q)

/-- Finite free-volume versions of the two second-moment estimates
in the Laplace argument. The outside boundary is arbitrary. -/
theorem markedVolume_moments (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β)
    (hs : Summable (G β)) (o : S) (R L : ℕ) (hL : L ≤ R)
    (hS : ∀ p ∈ box R, p + o.val ∈ S) :
    let w := markedVolume S β o
    (∑ K, ∑ M, w K * w M * count (palmSite S o) (box R) K M ^ 2) ≤
      36 * bubble (G β) (2*R) ^ 2 ∧
    (∑ K, ∑ M, w K * w M * pairCount (palmSite S o) (farPairs R L) K M) ≤
      36 * (bubble (G β) (2*R) - bubble (G β) L) ^ 2 :=
  embedded_moments (spinGraph S) (fun _ => β) (fun v : S => v.val) (G β) (chi β)
    o (palmSite S o) R L hL (fun _ => hβ) Subtype.val_injective
    (zero_lt_one.trans_le (chi_ge_one hβ hs)) (G_nonneg hβ) hs.hasSum
    (palm_envelope S hβ) (fun p hp => palmSite_val _ _ _ (hS p hp))

open Filter
open scoped Topology

/-- A row on a finite subset of the lattice with the full denominator.
The projected spin pair is zero for either designated terminal absent. -/
def palmRow (S : Finset Site) (β : ℝ) (x : Site) : ℝ :=
  (∑' y, spinPair S β x y) / chi β

theorem palmRow_eq (S : Finset Site) (β : ℝ) (x : S) :
    palmRow S β x.val = row (remaining (spinGraph S) (fun _ => β)) (palmWeight S β) x ∅ := by
  have hsup : Function.support (spinPair S β x.val) ⊆ Set.range (embedSites S) := by
    intro y hy
    by_cases h : y ∈ S
    · exact ⟨⟨y,h⟩,rfl⟩
    · exact (hy (by simp [spinPair,h])).elim
  rw [palmRow, ← (embedSites S).injective.tsum_eq hsup, tsum_fintype, row]
  simp_rw [palmWeight, ← mul_sum, one_div, inv_mul_eq_div]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [remaining_empty, palm_spin_pair]
  exact spinPair_eq β x.property y.property

theorem palmRow_tendsto {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) (x : Site) :
    Tendsto (fun S => palmRow S β x) atTop (𝓝 1) := by
  have hpt (y : Site) : Tendsto (fun S => spinPair S β x y) atTop (𝓝 (G β (y-x))) := by
    rw [← freeCorr_pair hβ]
    exact spinPair_tendsto hβ x y
  have hdom (S : Finset Site) (y : Site) : ‖spinPair S β x y‖ ≤ G β (y-x) := by
    by_cases h : x ∈ S ∧ y ∈ S
    · rw [spinPair_eq β h.1 h.2, Real.norm_eq_abs, abs_of_nonneg (finiteCorr_nonneg _ hβ _),
        ← freeCorr_pair hβ]
      exact finiteCorr_le S hβ _
    · rw [spinPair, dif_neg h, norm_zero]
      exact G_nonneg hβ _
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun S y => spinPair S β x y) (g := fun y => G β (y-x))
    (G_row_summable hs x) hpt (Eventually.of_forall hdom)
  rw [G_row_tsum] at ht
  have hχ := zero_lt_one.trans_le (chi_ge_one hβ hs)
  simpa only [palmRow, Pi.div_apply, div_self hχ.ne'] using ht.div_const (chi β)

/-- Finite eq:meanmeet with the two row factors exactly as needed
before the free limit. -/
theorem markedVolume_visit (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β)
    (hs : Summable (G β)) (o v : S) :
    let a := palmRow S β o.val * (spinPair S β o.val v.val * palmRow S β v.val)
    a ≤ joint (markedVolume S β o) v v ∧ joint (markedVolume S β o) v v ≤ 2*a := by
  have hh (x : S) : 0 ≤ palmWeight S β x :=
    div_nonneg zero_le_one (zero_le_one.trans (chi_ge_one hβ hs))
  dsimp only
  rw [palmRow_eq,palmRow_eq,spinPair_eq β o.property v.property,← palm_spin_pair S β o v]
  exact visit_bounds _ _ _ o v (fun _ => hβ) hh

theorem markedVolume_visit_le (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β)
    (hs : Summable (G β)) (o v : S) :
    joint (markedVolume S β o) v v ≤ 2 * G β (v.val-o.val) := by
  refine le_trans (markedVolume_visit S hβ hs o v).2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [palmRow_eq,palmRow_eq,spinPair_eq β o.property v.property]
  have hv : 0 ≤ row (remaining (spinGraph S) (fun _ => β)) (palmWeight S β) v ∅ :=
    sum_nonneg fun x _ => mul_nonneg
      (div_nonneg zero_le_one (zero_le_one.trans (chi_ge_one hβ hs)))
      (remaining_nonneg _ _ _ _ _ (fun _ => hβ))
  have hp := finiteCorr_nonneg S hβ (pair o.val v.val)
  refine le_trans (mul_le_of_le_one_left (mul_nonneg hp hv) (palm_row_le S hβ hs o)) ?_
  refine le_trans (mul_le_of_le_one_right hp (palm_row_le S hβ hs v)) ?_
  rw [← freeCorr_pair hβ]
  exact finiteCorr_le S hβ _

end
end IsingLattice
