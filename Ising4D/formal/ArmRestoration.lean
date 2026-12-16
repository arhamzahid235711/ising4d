import Ising4D.formal.InsertionLoss
import Ising4D.formal.Hole

/-!
# Restoring graph reductions in the marked current comparison

Restore exterior couplings in the short arm and interior couplings in
the long arm. Restoring a set of deleted terminal labels is allowed on
the same side. The two changes cost a supplemented exit and hit plus
two partition defects. This is the raw insertion, before localisation
of the marker and comparison of earlier supplements.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

/-- Use (hole) before its single-vertex union bound. -/
theorem hole_to_hit (G : Bonds E V) (j : E → ℝ) (U : Set V) (a y : V)
    (hj : ∀ e, 0 ≤ j e) :
    correlation G j (pair a y) - remaining G j U a y ≤ supplementedHit G j U a y := by
  have he : supplementedHit G j U a y =
      ∑ K : Set V, if ∃ z ∈ U, z ∈ K then clusterMass G j a y K else 0 :=
    clusterMass_test G j a y (fun K => ∃ z ∈ U, z ∈ K)
  rw [he]
  apply (hole G j U a y hj).2.1.trans_eq
  apply sum_congr rfl
  intro K _
  rw [disjoint_comm]
  simp only [Set.not_disjoint_iff]

/-- When restoring only strength changes incident to U and missing
labels in U, all the loss is bounded by a hit of U in the larger graph.
An unrelated mask X can be kept on both sides. -/
theorem leg_restoration (G : Bonds E V) (j d : E → ℝ) (X T U : Set V) (a y : V)
    (hd : ∀ e, 0 ≤ d e) (hdj : d ≤ j)
    (hchange : ∀ e, ¬ incident G U e → d e = j e) (ht : T ⊆ U) :
    terminalWeight (fun _ => 1) X a y * correlation G j (pair a y) -
      terminalWeight (fun _ => 1) (X ∪ T) a y * correlation G d (pair a y) ≤
        supplementedHit G j U a y := by
  have hj (e) := (hd e).trans (hdj e)
  have hle : eraseSites G U j ≤ d := by
    intro e
    by_cases he : incident G U e
    · simpa [eraseSites,eraseBonds,replaceOn,he] using hd e
    · simp [eraseSites,eraseBonds,replaceOn,he,hchange e he]
  by_cases hx : a ∈ X ∨ y ∈ X
  · have hx' : a ∈ X ∪ T ∨ y ∈ X ∪ T := hx.imp (fun h => Or.inl h) (fun h => Or.inl h)
    rw [terminalWeight_absent _ _ _ _ hx,terminalWeight_absent _ _ _ _ hx',zero_mul,zero_mul,
      sub_zero]
    exact eventMass_nonneg G j _ _ _ hj
  rw [terminalWeight, if_neg hx, one_mul]
  apply le_trans _ (hole_to_hit G j U a y hj)
  apply sub_le_sub_left
  by_cases hu : a ∈ U ∨ y ∈ U
  · rw [remaining_of_deleted _ _ _ _ _ hu]
    exact mul_nonneg (terminalWeight_nonneg (fun _ => zero_le_one) (X ∪ T) a y)
      (correlation_nonneg _ _ _ hd)
  · have ht' : ¬(a ∈ T ∨ y ∈ T) := mt (Or.imp (fun h => ht h) (fun h => ht h)) hu
    have hx' : ¬(a ∈ X ∪ T ∨ y ∈ X ∪ T) := by
      simp only [Set.mem_union]
      tauto
    rw [remaining,if_neg hu,terminalWeight,if_neg hx',one_mul]
    exact correlation_mono_strengths G d _ _ (eraseSites_nonneg G U j hj) hle

/-- Summing the restored terminal arm keeps h fixed, even when the set
of missing endpoints changes. -/
theorem row_restoration (G : Bonds E V) (j d : E → ℝ) (X T U : Set V) (a : V)
    (hd : ∀ e, 0 ≤ d e) (hdj : d ≤ j)
    (hchange : ∀ e, ¬ incident G U e → d e = j e) (ht : T ⊆ U)
    (h : V → ℝ) (hh : ∀ y, 0 ≤ h y) :
    terminalRow G j X a h - terminalRow G d (X ∪ T) a h ≤
      ∑ y, h y * supplementedHit G j U a y := by
  rw [terminalRow_eq_sum,terminalRow_eq_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro y _
  have hw (Z : Set V) : terminalWeight h Z a y =
      h y * terminalWeight (fun _ => 1) Z a y := by unfold terminalWeight; split <;> simp
  rw [hw X,hw (X ∪ T),mul_assoc,mul_assoc,← mul_sub]
  exact mul_le_mul_of_nonneg_left (leg_restoration G j d X T U a y hd hdj hchange ht) (hh y)

/-- D carries both reductions. J keeps only the inner reduction and L
only the outer one. K bounds all three strengths in the continuation.
X and Y are missing inner and outer labels. A margin of one bond in the
choice of m and M covers changes at either endpoint of a bond. -/
structure ArmGraphs (S : Finset Site) (o : Site) (m M : ℕ)
    (J L D K : bonds S → ℝ) (X Y : Set S) : Prop where
  nonneg : ∀ e, 0 ≤ D e
  inner : D ≤ J
  outer : D ≤ L
  bound_inner : J ≤ K
  bound_outer : L ≤ K
  short : ∀ e, radiusAt S o ((spinGraph S).left e) ≤ M → D e = J e
  long : ∀ e, m < radiusAt S o ((spinGraph S).left e) → D e = L e
  inner_mask : X ⊆ hitRegion S o m
  outer_mask : Y ⊆ exitRegion S o M

variable {S : Finset Site} {o : Site} {m M : ℕ}
variable {J L D K : bonds S → ℝ} {X Y : Set S} {β B C F H : ℝ}

theorem ArmGraphs.short_restore (q : ArmGraphs S o m M J L D K X Y) (a z : S) :
    terminalWeight (fun _ => 1) X a z * correlation (spinGraph S) J (pair a z) -
      terminalWeight (fun _ => 1) (X ∪ Y) a z * correlation (spinGraph S) D (pair a z) ≤
        supplementedHit (spinGraph S) J (exitRegion S o M) a z := by
  apply leg_restoration _ _ _ X Y _ a z q.nonneg q.inner _ q.outer_mask
  intro e he
  exact q.short e (not_lt.mp (fun h => he (Or.inl h)))

theorem ArmGraphs.long_restore (q : ArmGraphs S o m M J L D K X Y) (z : S)
    (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) :
    terminalRow (spinGraph S) L Y z h - terminalRow (spinGraph S) D (X ∪ Y) z h ≤
      ∑ y, h y * supplementedHit (spinGraph S) L (hitRegion S o m) z y := by
  rw [Set.union_comm]
  apply row_restoration _ _ _ Y X _ z q.nonneg q.outer _ q.inner_mask h hh
  intro e he
  exact q.long e (not_le.mp (fun h => he (Or.inl h)))

/-- Partition losses for both outgoing restrictions. A joint test is
allowed. In this estimate it reads no additional middle bonds. -/
theorem ArmGraphs.penalty (q : ArmGraphs S o m M J L D K X Y)
    (g : GapScale β B C m M) (hub : ∀ e, K e ≤ β)
    (I O : bonds S → Prop) (hi : ∀ e, I e → radiusAt S o ((spinGraph S).left e) ≤ m)
    (ho : ∀ e, O e → M < radiusAt S o ((spinGraph S).left e)) :
    insertionPenalty (spinGraph S) J L D I O (fun _ => False) ≤ 4 * gapError B C m M := by
  let P := fun e => M < radiusAt S o ((spinGraph S).left e)
  let Q := fun e => radiusAt S o ((spinGraph S).left e) ≤ m
  have h₁ : SpansGap (spinGraph S) (radiusAt S o) m M (fun e => I e ∨ False) P :=
    Or.inl ⟨fun e h => hi e (h.elim id False.elim),fun _ h => LT.lt.le h⟩
  have h₂ : SpansGap (spinGraph S) (radiusAt S o) m M (fun e => O e ∨ False) Q :=
    Or.inr ⟨fun e h => (ho e (h.elim id False.elim)).le,fun _ h => h⟩
  have ha := g.partial_defect S o J D _ P q.nonneg q.inner
    (fun e => (q.bound_inner e).trans (hub e)) (fun e h => q.short e (not_lt.mp h)) h₁
  have hb := g.partial_defect S o L D _ Q q.nonneg q.outer
    (fun e => (q.bound_outer e).trans (hub e)) (fun e h => q.long e (not_le.mp h)) h₂
  have hp := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  unfold insertionPenalty
  linarith only [ha.1, hb.1, hp]

/-- Product deficit and the two partition defects are paid against
unnormalised arm masses. E and W are upper bounds for exit and hit.
P and H are the annulus cost and near-terminal contribution. -/
theorem restoration_arithmetic {u v l d F E W P H b q r : ℝ}
    (hq : 0 ≤ q) (hv : 0 ≤ v) (hd : 0 ≤ d) (hl : 0 ≤ l) (hlF : l ≤ F)
    (hdF : d ≤ F) (hvq : v ≤ q)
    (he : 0 ≤ E) (hw : 0 ≤ W) (hp : 0 ≤ P) (hh : 0 ≤ H)
    (huv : u - v ≤ E) (hld : l - d ≤ W) (hr : r ≤ 4 * P)
    (hb : b ≤ E * F + q * (H + W + 2 * P * F)) :
    2 * b + (u * l - v * d) + r * (v * d) ≤
      4 * (E * F + q * (H + W + 2 * P * F)) := by
  have hdif : u * l - v * d ≤ E * F + q * W := by
    rw [show u * l - v * d = (u-v) * l + v * (l-d) by ring]
    apply add_le_add
    · exact mul_le_mul huv hlF hl he
    · exact (mul_le_mul_of_nonneg_left hld hv).trans (mul_le_mul_of_nonneg_right hvq hw)
  have hpen := mul_le_mul hr (mul_le_mul hvq hdF hd hq) (mul_nonneg hv hd)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hp)
  linarith only [hb,hdif,hpen,mul_nonneg he (hl.trans hlF),mul_nonneg hq hh,mul_nonneg hq hw]

/-- Restore both arms at a single mark. The same price as for the raw
insertion suffices up to a factor four. In particular the charged short
correlation may be zero. -/
theorem ArmGraphs.restored_error (q : ArmGraphs S o m M J L D K X Y)
    (g : GapScale β B C m M) (hub : ∀ e, K e ≤ β)
    (I O : bonds S → Prop) (hi : ∀ e, I e → radiusAt S o ((spinGraph S).left e) ≤ m)
    (ho : ∀ e, O e → M < radiusAt S o ((spinGraph S).left e))
    (a z : S) (ha : 4 * radiusAt S o a ≤ M)
    (hl : 4*m ≤ radiusAt S o z) (hr : 4 * radiusAt S o z ≤ M)
    (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) (hF : 0 ≤ F)
    (hrow : ∀ u, radiusAt S o u ≤ M → terminalRow (spinGraph S) K ∅ u h ≤ F)
    (hnear : nearTerminals S o M D z h ≤ H) :
    insertionError (spinGraph S) J L D I O (fun _ => False)
        (fun x => radiusAt S o x ≤ m) (fun x => M < radiusAt S o x) X Y a z h ≤
      4 * insertionPrice B C F H m M (radiusAt S o z) (correlation (spinGraph S) D (pair a z)) := by
  have hJ (e) := (q.nonneg e).trans (q.inner e)
  have hL (e) := (q.nonneg e).trans (q.outer e)
  have hj (e) := (q.bound_inner e).trans (hub e)
  have hl' (e) := (q.bound_outer e).trans (hub e)
  have hDK : D ≤ K := q.inner.trans q.bound_inner
  have he := (exitbox_rate g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared
    g.large S J hJ hj o a z ha hr).2
  have hi' := hitbox_row g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared
    g.small S L K hL q.bound_outer hl' o z hl ∅ h hh hF (fun u hu => hrow u (by omega))
  simp [terminalWeight] at hi'
  have hb := g.exception_rate S o D K q.nonneg hDK (fun e => (hDK e).trans (hub e))
    a z ha hl hr (X ∪ Y) h hh hF hrow hnear
  have he0 := eventMass_nonneg (spinGraph S) J (pair a z) 0
    (fun N => Touch (spinGraph S) N (· ∈ exitRegion S o M) a) hJ
  have hi0 := sum_nonneg (s := univ) (fun y _ => mul_nonneg (hh y)
    (eventMass_nonneg (spinGraph S) L (pair z y) 0
      (fun N => Touch (spinGraph S) N (· ∈ hitRegion S o m) z) hL))
  have hlF := (terminalRow_mono (spinGraph S) K L ∅ Y z h hL q.bound_outer
    (Set.empty_subset _) hh).trans (hrow z (by omega))
  have hdF := (terminalRow_mono (spinGraph S) K D ∅ (X ∪ Y) z h q.nonneg hDK
    (Set.empty_subset _) hh).trans (hrow z (by omega))
  have hq := correlation_nonneg (spinGraph S) D (pair a z) q.nonneg
  have hw : terminalWeight (fun _ => 1) (X ∪ Y) a z ≤ 1 := by
    unfold terminalWeight
    split <;> simp
  have hv := mul_nonneg (terminalWeight_nonneg (fun _ => zero_le_one) (X ∪ Y) a z) hq
  have hvq := mul_le_of_le_one_left hq hw
  exact restoration_arithmetic hq hv
    (terminalRow_nonneg _ _ _ _ _ q.nonneg hh) (terminalRow_nonneg _ _ _ _ _ hL hh)
    hlF hdF hvq (he0.trans he) (hi0.trans hi') g.error_nonneg
    ((nearTerminals_nonneg S o M D z h q.nonneg hh).trans hnear)
    ((q.short_restore a z).trans he) ((q.long_restore z h hh).trans hi')
    (q.penalty g hub I O hi ho) hb

/-- A raw, marked version of (gapinsert) on the two target graphs.
The test reads the realized terminal, the inner counts in the first
arm, and the outer counts in the second arm. This theorem is uniform
in that joint test. Earlier supplement counts can be fixed as
parameters here. Their independent restoration is a separate cost. -/
theorem ArmGraphs.restored_band (q : ArmGraphs S o m M J L D K X Y)
    (g : GapScale β B C m M) (hub : ∀ e, K e ≤ β)
    (I O : bonds S → Prop) (hi : ∀ e, I e → radiusAt S o ((spinGraph S).left e) ≤ m)
    (ho : ∀ e, O e → M < radiusAt S o ((spinGraph S).left e))
    (a : S) (ha : 4 * radiusAt S o a ≤ M)
    (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) (hF : 0 ≤ F)
    (hrow : ∀ u, radiusAt S o u ≤ M → terminalRow (spinGraph S) K ∅ u h ≤ F)
    (P : Finset S) (w : S → ℝ) (hw : ∀ z ∈ P, 0 ≤ w z)
    (hl : ∀ z ∈ P, 4*m ≤ radiusAt S o z) (hr : ∀ z ∈ P, 4 * radiusAt S o z ≤ M)
    (hnear : ∀ z ∈ P, nearTerminals S o M D z h ≤ H)
    (Ψ : S → S → Counts (bonds S) → Counts (bonds S) → ℝ)
    (ht : ∀ z ∈ P, ∀ y, PairObserves I O (Ψ z y))
    {Z : ℝ} (hb : ∀ z ∈ P, ∀ y n k, |Ψ z y n k| ≤ Z) :
    |(∑ z ∈ P, w z * terminalVisit (spinGraph S) D (X ∪ Y) a z h (fun y _ => Ψ z y)) -
      ∑ z ∈ P, w z * splitVisit (spinGraph S) J L X Y a z h (fun y _ => Ψ z y)| ≤
      4 * Z * ∑ z ∈ P, w z * insertionPrice B C F H m M (radiusAt S o z)
        (correlation (spinGraph S) D (pair a z)) := by
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z hz
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw z hz),mul_left_comm (4*Z)]
  apply mul_le_mul_of_nonneg_left _ (hw z hz)
  have hx : z ∉ X ∪ Y := by
    have h₁ := hl z hz
    have h₂ := hr z hz
    have h₀ := g.small.pos
    rintro (h | h)
    · have hu : radiusAt S o z ≤ m := q.inner_mask h
      omega
    · have hu : M < radiusAt S o z := q.outer_mask h
      omega
  have hI (e) (he : I e ∨ False) : D e = J e :=
    q.short e ((hi e (he.elim id False.elim)).trans g.lt.le)
  have hO (e) (he : O e ∨ False) : D e = L e :=
    q.long e (g.lt.trans (ho e (he.elim id False.elim)))
  have hΨ (y : S) : MiddleTest I O (fun _ => False) (fun _ => Ψ z y) :=
    fun _ n k _ n' k' _ hn hk => ht z hz y n k n' k' hn hk
  have hp := (abs_nonneg _).trans (hb z hz a 0 0)
  apply (gap_insert (spinGraph S) J L D I O (fun _ => False)
    (fun x => radiusAt S o x ≤ m) (fun x => M < radiusAt S o x) X Y a z h _
    q.nonneg q.inner q.outer hI hO hi ho hh hx hΨ (fun y _ => hb z hz y)).trans
  apply (mul_le_mul_of_nonneg_left (q.restored_error g hub I O hi ho a z ha
    (hl z hz) (hr z hz) h hh hF hrow (hnear z hz)) hp).trans_eq
  ring

end
end IsingLattice
