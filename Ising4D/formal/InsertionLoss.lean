import Ising4D.formal.Bypass
import Ising4D.formal.GapInsertion

/-!
# First insertion losses before amplification

A switched bad pair is charged to a near terminal, a short arm that
exits, a long arm that hits, or a crossing away from its root in one of
the two arms. The supplementary currents used for these charges need
never coexist with a tested observation. All estimates here are for the
raw marker on a common reduced graph. No arm mass is inverted.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]

/-- A union bound under two unnormalised source measures. -/
theorem insertion_union (G : Bonds E V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (d : V → ℕ) (m M : ℕ) (a y z : V) :
    insertionException G J (fun x => d x ≤ m) (fun x => M < d x) a y z ≤
      correlation G J (pair a z) *
        (if d y ≤ M then correlation G J (pair z y) else 0) +
      observe G J (pair a z)
        (fun n => if ArmFault G d m M {v | M < d v} a n then 1 else 0) *
        correlation G J (pair z y) +
      correlation G J (pair a z) * observe G J (pair z y)
        (fun n => if ArmFault G d m M {u | d u ≤ m} z n then 1 else 0) := by
  let A := fun _ _ : Counts E => if d y ≤ M then (1 : ℝ) else 0
  let B := fun n _ : Counts E => if ArmFault G d m M {v | M < d v} a n then (1 : ℝ) else 0
  let C := fun _ k : Counts E => if ArmFault G d m M {u | d u ≤ m} z k then (1 : ℝ) else 0
  have ha (n k) : |A n k| ≤ 1 := by unfold A; split <;> simp
  have hb (n k) : |B n k| ≤ 1 := by unfold B; split <;> simp
  have hc (n k) : |C n k| ≤ 1 := by unfold C; split <;> simp
  have hab (n k) : |A n k + B n k| ≤ 1+1 := (abs_add_le _ _).trans (add_le_add (ha n k) (hb n k))
  have habc (n k) : |A n k + B n k + C n k| ≤ 1+1+1 :=
    (abs_add_le _ _).trans (add_le_add (hab n k) (hc n k))
  refine le_trans (pairW_mono _ _ _ _ _ hJ hJ (eventTest_bound _) habc ?_) ?_
  · intro n k _ _
    have hcov : InsertionBad G (fun x => d x ≤ m) (fun x => M < d x) a y n k →
        d y ≤ M ∨ ArmFault G d m M {v | M < d v} a n ∨ ArmFault G d m M {u | d u ≤ m} z k := by
      rintro (hy | ht | hn | hk)
      · exact Or.inl (not_lt.mp hy)
      · exact Or.inr (Or.inl (Or.inl ht))
      · exact Or.inr (Or.inl (Or.inr hn))
      · exact Or.inr (Or.inr (Or.inr hk))
    unfold eventTest A B C
    split_ifs <;> norm_num
    tauto
  · rw [pairW_add _ _ _ _ _ _ _ hab hc, pairW_add _ _ _ _ _ _ _ ha hb]
    have hA : pairW G J J (pair a z) (pair z y) A =
        correlation G J (pair a z) * (if d y ≤ M then correlation G J (pair z y) else 0) := by
      rw [pairW_const]
      split <;> simp
    have hB := pairW_first_test G J J (pair a z) (pair z y) (fun n => B n 0) (fun n => hb n 0)
    have hC : pairW G J J (pair a z) (pair z y) C =
        correlation G J (pair a z) * observe G J (pair z y) (C 0) := by
      rw [pairW_observe G J J _ _ C hc]
      exact observe_const G J (pair a z) (observe G J (pair z y) (C 0))
    exact le_of_eq (congrArg₂ (· + ·) (congrArg₂ (· + ·) hA hB) hC)

variable {β B C F H : ℝ} {m M : ℕ}

/-- A single terminal in the common graph. The two terms with gapError
are from neutral crossings, once for each possible faulty arm. -/
theorem GapScale.insertion_exception (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ β) (a y z : S) :
    insertionException (spinGraph S) j (fun x => radiusAt S o x ≤ m)
        (fun x => M < radiusAt S o x) a y z ≤
    (supplementedHit (spinGraph S) j (exitRegion S o M) a z +
        2 * gapError B C m M * correlation (spinGraph S) j (pair a z)) *
          correlation (spinGraph S) j (pair z y) +
      correlation (spinGraph S) j (pair a z) *
        ((if radiusAt S o y ≤ M then correlation (spinGraph S) j (pair z y) else 0) +
          supplementedHit (spinGraph S) j (hitRegion S o m) z y) := by
  have h₁ := g.armFault_rate S o j hj hub (exitRegion S o M) (Or.inr Set.Subset.rfl) a z
  have h₂ := g.armFault_rate S o j hj hub (hitRegion S o m) (Or.inl Set.Subset.rfl) z y
  apply (insertion_union (spinGraph S) j hj (radiusAt S o) m M a y z).trans
  apply le_trans (add_le_add (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right h₁ (correlation_nonneg _ _ _ hj)))
    (mul_le_mul_of_nonneg_left h₂ (correlation_nonneg _ _ _ hj)))
  exact le_of_eq (by ring)

/-- Contribution of terminals inside the outer section, before masking. -/
def nearTerminals (S : Finset Site) (o : Site) (M : ℕ) (j : bonds S → ℝ)
    (z : S) (h : S → ℝ) : ℝ :=
  ∑ y, h y * if radiusAt S o y ≤ M then correlation (spinGraph S) j (pair z y) else 0

theorem nearTerminals_nonneg (S : Finset Site) (o : Site) (M : ℕ) (j : bonds S → ℝ)
    (z : S) (h : S → ℝ) (hj : ∀ e, 0 ≤ j e) (hh : ∀ y, 0 ≤ h y) :
    0 ≤ nearTerminals S o M j z h := by
  apply sum_nonneg
  intro y _
  apply mul_nonneg (hh y)
  split
  · exact correlation_nonneg _ _ _ hj
  · exact le_rfl

theorem insertionException_nonneg (G : Bonds E V) (j : E → ℝ) (A D : V → Prop)
    (a y z : V) (hj : ∀ e, 0 ≤ j e) :
    0 ≤ insertionException G j A D a y z := by
  rw [insertionException,pairW_eq_tsum]
  refine tsum_nonneg fun p => mul_nonneg
    (mul_nonneg (W_nonneg G j _ hj _) (W_nonneg G j _ hj _)) ?_
  unfold eventTest
  split <;> simp

/-- Summation over the realized endpoint preserves the denominator.
The mask may be dropped in an upper bound by positivity. -/
theorem GapScale.weighted_exception (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ β) (a z : S) (X : Set S) (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) :
    (∑ y, terminalWeight h X a y * insertionException (spinGraph S) j
        (fun x => radiusAt S o x ≤ m) (fun x => M < radiusAt S o x) a y z) ≤
    (supplementedHit (spinGraph S) j (exitRegion S o M) a z +
        2 * gapError B C m M * correlation (spinGraph S) j (pair a z)) *
          terminalRow (spinGraph S) j ∅ z h +
      correlation (spinGraph S) j (pair a z) *
        (nearTerminals S o M j z h +
          ∑ y, h y * supplementedHit (spinGraph S) j (hitRegion S o m) z y) := by
  rw [terminalRow_eq_sum,nearTerminals,← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have hw : terminalWeight h X a y ≤ h y := by
    unfold terminalWeight
    split
    · exact hh y
    · exact le_rfl
  apply le_trans (mul_le_mul hw (g.insertion_exception S o j hj hub a y z)
    (insertionException_nonneg _ _ _ _ _ _ _ hj) (hh y))
  rw [show terminalWeight h ∅ z y = h y by simp [terminalWeight]]
  exact le_of_eq (by ring)

/-- Four visible costs in (inserror). The first uses the exit bound and
the next three are multiplied by the actual short-arm correlation.
F bounds the continuation row, H the contribution of near terminals. -/
def insertionPrice (B C F H : ℝ) (m M d : ℕ) (q : ℝ) : ℝ :=
  hitExitFactor B C * crossingLog M / (M : ℝ)^2 * F +
    q * (H + windowFactor B * (144 * C * F) * ((m : ℝ)^2 * crossingLog m) /
      (1 + (d : ℝ))^2 + 2 * gapError B C m M * F)

/-- All incoming and outgoing weights here use the same strengths j.
A stronger graph is permitted for bounding the continuation row. -/
theorem GapScale.exception_rate (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hjk : j ≤ k) (hub : ∀ e, j e ≤ β)
    (a z : S) (ha : 4 * radiusAt S o a ≤ M)
    (hl : 4*m ≤ radiusAt S o z) (hr : 4 * radiusAt S o z ≤ M)
    (X : Set S) (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) (hF : 0 ≤ F)
    (hrow : ∀ u, radiusAt S o u ≤ M → terminalRow (spinGraph S) k ∅ u h ≤ F)
    (hnear : nearTerminals S o M j z h ≤ H) :
    (∑ y, terminalWeight h X a y * insertionException (spinGraph S) j
        (fun x => radiusAt S o x ≤ m) (fun x => M < radiusAt S o x) a y z) ≤
    insertionPrice B C F H m M (radiusAt S o z) (correlation (spinGraph S) j (pair a z)) := by
  have he := (exitbox_rate g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared
    g.large S j hj hub o a z ha hr).2
  have hi := hitbox_row g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared
    g.small S j k hj hjk hub o z hl ∅ h hh hF (fun u hu => hrow u (by omega))
  simp [terminalWeight] at hi
  have hcap := (terminalRow_mono (spinGraph S) k j ∅ ∅ z h hj hjk Set.Subset.rfl hh).trans
    (hrow z (by omega))
  have hq := correlation_nonneg (spinGraph S) j (pair a z) hj
  have hp := mul_nonneg (mul_nonneg zero_le_two g.error_nonneg) hq
  have he0 := eventMass_nonneg (spinGraph S) j (pair a z) 0
    (fun N => Touch (spinGraph S) N (· ∈ exitRegion S o M) a) hj
  apply (g.weighted_exception S o j hj hub a z X h hh).trans
  apply le_trans (add_le_add
    (mul_le_mul (add_le_add he (le_refl _)) hcap
      (terminalRow_nonneg _ _ _ _ _ hj hh) (add_nonneg (he0.trans he) hp))
    (mul_le_mul_of_nonneg_left (add_le_add hnear hi) hq))
  unfold insertionPrice
  exact le_of_eq (by ring)

/-- The two tests share the whole uncoloured total. All dependence on
the inner and outer coloured counts may be joint. -/
theorem raw_insertion [Fintype V] (G : Bonds E V) (j : E → ℝ)
    (I O : E → Prop) (L R : V → Prop) (a z : V) (X : Set V) (h : V → ℝ)
    (Ψ : V → Counts E → Counts E → Counts E → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hi : ∀ e, I e → L (G.left e)) (ho : ∀ e, O e → R (G.left e))
    (hh : ∀ y, 0 ≤ h y) (hz : z ∉ X) (ht : ∀ y, Joint I O (Ψ y))
    {D : ℝ} (hb : ∀ y N n k, |Ψ y N n k| ≤ D) :
    |terminalVisit G j X a z h Ψ - splitVisit G j j X X a z h Ψ| ≤
      2 * D * ∑ y, terminalWeight h X a y * insertionException G j L R a y z := by
  rw [terminalVisit,splitVisit,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  rw [armWeight_common h X a y z hz,← mul_sub,abs_mul,
    abs_of_nonneg (terminalWeight_nonneg hh X a y),mul_left_comm (2*D)]
  exact mul_le_mul_of_nonneg_left (tested_insertion G j I O L R a y z (Ψ y)
    hj hi ho (ht y) (hb y)) (terminalWeight_nonneg hh X a y)

/-- Finite raw-marker (insjoint) with all loss terms in (inserror).
For a constant weight on P this is the joint band average. It also
allows nonconstant nonnegative mark weights and tests depending on z.
No cap or localisation of the marker is assumed or concluded here. -/
theorem GapScale.raw_insertion_band (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hjk : j ≤ k) (hub : ∀ e, j e ≤ β)
    (I O : bonds S → Prop) (hi : ∀ e, I e → radiusAt S o ((spinGraph S).left e) ≤ m)
    (ho : ∀ e, O e → M < radiusAt S o ((spinGraph S).left e))
    (a : S) (ha : 4 * radiusAt S o a ≤ M)
    (X : Set S) (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) (hF : 0 ≤ F)
    (hrow : ∀ u, radiusAt S o u ≤ M → terminalRow (spinGraph S) k ∅ u h ≤ F)
    (P : Finset S) (w : S → ℝ) (hw : ∀ z ∈ P, 0 ≤ w z) (hx : ∀ z ∈ P, z ∉ X)
    (hl : ∀ z ∈ P, 4*m ≤ radiusAt S o z) (hr : ∀ z ∈ P, 4 * radiusAt S o z ≤ M)
    (hnear : ∀ z ∈ P, nearTerminals S o M j z h ≤ H)
    (Ψ : S → S → Counts (bonds S) → Counts (bonds S) → Counts (bonds S) → ℝ)
    (ht : ∀ z ∈ P, ∀ y, Joint I O (Ψ z y))
    {D : ℝ} (hb : ∀ z ∈ P, ∀ y N n l, |Ψ z y N n l| ≤ D) :
    |(∑ z ∈ P, w z * terminalVisit (spinGraph S) j X a z h (Ψ z)) -
      ∑ z ∈ P, w z * splitVisit (spinGraph S) j j X X a z h (Ψ z)| ≤
      2 * D * ∑ z ∈ P, w z * insertionPrice B C F H m M (radiusAt S o z)
        (correlation (spinGraph S) j (pair a z)) := by
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z hz
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw z hz),mul_left_comm (2*D)]
  apply mul_le_mul_of_nonneg_left _ (hw z hz)
  have hp := (abs_nonneg _).trans (hb z hz a 0 0 0)
  apply (raw_insertion (spinGraph S) j I O (fun x => radiusAt S o x ≤ m)
    (fun x => M < radiusAt S o x) a z X h _ hj hi ho hh (hx z hz) (ht z hz) (hb z hz)).trans
  exact mul_le_mul_of_nonneg_left (g.exception_rate S o j k hj hjk hub a z ha
    (hl z hz) (hr z hz) X h hh hF hrow (hnear z hz)) (mul_nonneg zero_le_two hp)

end
end IsingLattice
