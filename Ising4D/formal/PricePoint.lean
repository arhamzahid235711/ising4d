import Ising4D.formal.PriceJoint

/-!
# Pointwise cost at a mark in the current model

The first view is the marked original arm. The second is evaluated
with the precise random erasure and terminal mask. For removed or
geometrically exceptional marks a direct two-leg estimate is available
without any hypothesis on a local comparison.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset Ordered HitSquare ConnectedHit Simultaneous Detector
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ)

/-- The two legs of an unrestricted visit in the stated graph. -/
def legs (a v : V) (h : V → ℝ) : ℝ :=
  correlation G J (pair a v) * amount G J h v ∅

def markedLaw (a v : V) (h : V → ℝ) (I O : E → Prop) : View V → ℝ :=
  atMark (law G J a v h I O ∅) v

def laterLaw (b v : V) (k : V → ℝ) (I O : E → Prop) (L : Set V) (t : View V) : View V → ℝ :=
  atMark (law G J b v k I O (t.1 ∩ L)) v

def payment (b : V) (k : V → ℝ) (t : View V) : ℝ := amount G J k b t.1

theorem legs_nonneg (a v : V) (h : V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    0 ≤ legs G J a v h :=
  mul_nonneg (correlation_nonneg _ _ _ hJ) (amount_nonneg _ _ _ _ _ hJ hh)

theorem markedLaw_nonneg (a v : V) (h : V → ℝ) (I O : E → Prop)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (t : View V) :
    0 ≤ markedLaw G J a v h I O t :=
  atMark_nonneg (law_nonneg _ _ _ _ _ _ _ _ hJ hh) v t

theorem laterLaw_nonneg (b v : V) (k : V → ℝ) (I O : E → Prop) (L : Set V)
    (hJ : ∀ e, 0 ≤ J e) (hk : ∀ x, 0 ≤ k x) (t u : View V) :
    0 ≤ laterLaw G J b v k I O L t u :=
  atMark_nonneg (law_nonneg _ _ _ _ _ _ _ _ hJ hk) v u

theorem markedLaw_mass (a v : V) (h : V → ℝ) (I O : E → Prop) :
    (∑ t, markedLaw G J a v h I O t) = legs G J a v h := by
  rw [markedLaw,law_mark_mass,remaining_empty]
  rfl

theorem laterLaw_mass (b v : V) (k : V → ℝ) (I O : E → Prop) (L : Set V)
    (hJ : ∀ e, 0 ≤ J e) (hk : ∀ x, 0 ≤ k x) (t : View V) :
    (∑ u, laterLaw G J b v k I O L t u) ≤ legs G J b v k := by
  rw [laterLaw,law_mark_mass]
  exact mul_le_mul (remaining_le _ _ _ _ _ hJ)
    (row_antitone G J k v hJ hk (Set.empty_subset _))
    (amount_nonneg _ _ _ _ _ hJ hk) (correlation_nonneg _ _ _ hJ)

theorem pairAt_raw (a b v : V) (h k : V → ℝ) (L T : Set V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    pairAt G J a b h k L T v ≤ legs G J a v h * legs G J b v k := by
  let I := fun _ : E => False
  rw [pairAt_lift G J a b h k I I L T v,← markedLaw_mass G J a v h I I,sum_mul]
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
    (markedLaw_nonneg G J a v h I I hJ hh t)
  apply le_trans _ (laterLaw_mass G J b v k I I L hJ hk t)
  exact sum_le_sum fun u _ =>
    mul_le_of_le_one_right (laterLaw_nonneg G J b v k I I L hJ hk t u) (price_bounds _ _).2

theorem sideAt_raw (a b v : V) (h k : V → ℝ) (P : Set V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    sideAt G J a b h k P v ≤ legs G J a v h * amount G J k b ∅ := by
  let I := fun _ : E => False
  rw [sideAt_lift G J a b h k I I P v,← markedLaw_mass G J a v h I I,sum_mul]
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
    (markedLaw_nonneg G J a v h I I hJ hh t)
  exact (mul_le_of_le_one_right (amount_nonneg G J k b t.1 hJ hk)
    (price_bounds _ _).2).trans (row_antitone G J k b hJ hk (Set.empty_subset _))

/-- The localisation of the reciprocal retains both triples on the
original graph and the first-dependent remaining graph respectively. -/
theorem pairAt_local (a b v : V) (h k : V → ℝ) (I O : E → Prop) (L T : Set V)
    (hv : v ∈ T) (ho : ∀ e, incident G Tᶜ e → O e)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    pairAt G J a b h k L T v ≤
      jointI (markedLaw G J a v h I O) (laterLaw G J b v k I O L)
        (fun _ H Q => price H Q) := by
  rw [pairAt_lift G J a b h k I O L T v]
  apply sum_le_sum
  intro t _
  by_cases ht : markedLaw G J a v h I O t = 0
  · unfold markedLaw at ht
    simp only [markedLaw,ht,zero_mul,le_refl]
  refine mul_le_mul_of_nonneg_left ?_ (markedLaw_nonneg _ _ _ _ _ _ _ hJ hh t)
  have h₁ := marked_support G J a v h I O ∅ t ht
  have h₂ := marked_inside G J a v h I O ∅ t ht T hv ho
  apply sum_le_sum
  intro u _
  by_cases hu : laterLaw G J b v k I O L t u = 0
  · unfold laterLaw at hu
    simp only [laterLaw,hu,zero_mul,le_refl]
  refine mul_le_mul_of_nonneg_left ?_ (laterLaw_nonneg G J b v k I O L hJ hk t u)
  have h₃ := marked_support G J b v k I O (t.1 ∩ L) u hu
  exact price_local (Set.subset_inter h₁.2.2 h₂) h₃.2.2
    (Set.not_disjoint_iff.mpr ⟨v,h₃.2.1,h₁.2.1⟩)

/-- P is arbitrary fixed data. The set R need only be a subset of P
containing the mark. -/
theorem sideAt_local (a b v : V) (h k : V → ℝ) (I O : E → Prop) (P R : Set V)
    (hv : v ∈ R) (hP : R ⊆ P)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    sideAt G J a b h k P v ≤
      jointII (markedLaw G J a v h I O) (payment G J b k) (fun _ H => price H R) := by
  rw [sideAt_lift G J a b h k I O P v]
  apply sum_le_sum
  intro t _
  by_cases ht : markedLaw G J a v h I O t = 0
  · unfold markedLaw at ht
    simp only [markedLaw,ht,zero_mul,le_refl]
  refine mul_le_mul_of_nonneg_left ?_ (markedLaw_nonneg G J a v h I O hJ hh t)
  have h₁ := marked_support G J a v h I O ∅ t ht
  exact mul_le_mul_of_nonneg_left (price_local h₁.2.2 hP
    (Set.not_disjoint_iff.mpr ⟨v,hv,h₁.2.1⟩)) (amount_nonneg G J k b _ hJ hk)

/-- Equation (eapprox). The comparison of terminal rules needs only
the earlier deletion set. Removing the additional holes uses Griffiths. -/
theorem payment_le (a b v : V) (h k : V → ℝ) (r : V → ℕ) (s : ℕ) (O : E → Prop)
    (ha : r a ≤ s) (hJ : ∀ e, 0 ≤ J e) (hk : ∀ x, 0 ≤ k x)
    (M : Set V → ℝ) (δ : ℝ)
    (he : ∀ S : Set V, S ⊆ {z | r z ≤ s} → amount G J k b S ≤ M S + δ)
    (t : View V) (ht : markedLaw G J a v h (above G r s) O t ≠ 0) :
    payment G J b k t ≤ M t.2.1 + δ := by
  have hs := marked_support G J a v h (above G r s) O ∅ t ht
  apply (row_antitone G J k b hJ hk hs.1).trans
  apply he
  unfold markedLaw at ht
  rw [atMark,if_pos (atMark_mem ht)] at ht
  obtain ⟨N,rfl⟩ := law_support G J a v h _ O ∅ t ht
  exact fun z hz => local_height G r a s ha N z hz

end
end IsingCurrent.Price
