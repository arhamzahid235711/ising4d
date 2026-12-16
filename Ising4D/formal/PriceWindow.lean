import Ising4D.formal.PriceWeighted

/-!
# Restoring the actual graph at a retained mark

A single protected neighbourhood of v suffices simultaneously for
every later deletion D and every earlier subset A of D. This is the
uniformity needed before reading the full first observation.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Price Detector ConnectedHit
open scoped Classical

variable {S : Finset Site} {β γ B C : ℝ} {s M m N R : ℕ}
variable {j k : bonds S → ℝ} {v : S}

/-- The actual graph j, earlier graph k, and constant ambient γ.
The earlier set may be dense in the box around zero. -/
structure MarkSite (S : Finset Site) (γ : ℝ) (M N R : ℕ) (j k : bonds S → ℝ) (v : S) : Prop where
  lower : ∀ e, 0 ≤ j e
  le : j ≤ k
  upper : ∀ e, k e ≤ γ
  common : ∀ e, spinRadius S ((spinGraph S).left e) ≤ M → j e = k e
  free : ∀ e, radiusAt S v.val ((spinGraph S).left e) < N → j e = γ
  far : R ≤ spinRadius S v

theorem MarkSite.j_bound (q : MarkSite S γ M N R j k v) : ∀ e, j e ≤ γ :=
  fun e => (q.le e).trans (q.upper e)

theorem MarkSite.k_nonneg (q : MarkSite S γ M N R j k v) : ∀ e, 0 ≤ k e :=
  fun e => (q.lower e).trans (q.le e)

theorem MarkSite.k_free (q : MarkSite S γ M N R j k v)
    (e) (he : radiusAt S v.val ((spinGraph S).left e) < N) : k e = γ :=
  le_antisymm (q.upper e) ((q.free e he).symm.trans_le (q.le e))

theorem MarkSite.first_restore (q : MarkSite S γ M N R j k v)
    (g : MarkScale β γ B C s M m N R) :
    Restore (spinGraph S) k j (fun e => ¬above (spinGraph S) (spinRadius S) s e ∨
      ¬markWindow S v m e) (gapError B C s M + gapError B C m N) := by
  apply g.origin.restore_union g.displaced S 0 v.val _ _ _ _ (fun e => j e ≠ k e)
    q.lower q.le (fun e => (q.upper e).trans g.upper) (fun e he => not_not.mp he)
  · have hz : radiusAt S 0 = spinRadius S := by funext z; simp [radiusAt,spinRadius]
    rw [hz]
    exact Or.inl ⟨fun _ he => not_lt.mp (fun h => he (Or.inl h)),fun e he =>
      le_of_not_gt (fun h => he (q.common e h.le))⟩
  · exact Or.inl ⟨fun _ he => not_lt.mp (fun h => he (Or.inl h)),fun e he =>
      le_of_not_gt (fun h => he ((q.free e h).trans (q.k_free e h).symm))⟩

theorem MarkSite.outer_restore (q : MarkSite S γ M N R j k v)
    (g : MarkScale β γ B C s M m N R) :
    Restore (spinGraph S) (fun _ => γ) j (fun e => ¬markWindow S v m e) (gapError B C m N) := by
  apply g.displaced.restore S v.val _ _ _ (fun e => j e ≠ γ)
    q.lower q.j_bound (fun _ => g.upper) (fun e he => not_not.mp he)
  exact Or.inl ⟨fun _ he => not_lt.mp (fun h => he (Or.inl h)),fun e he =>
    le_of_not_gt (fun h => he (q.free e h))⟩

theorem untouched_at_mark {D : Set S} (hd : ∀ x ∈ D, N < radiusAt S v.val x)
    (e : bonds S) (he : radiusAt S v.val ((spinGraph S).left e) < N) :
    ¬incident (spinGraph S) D e := by
  intro hi
  have hw := (radiusAt_height S v.val e).2
  exact hi.elim (fun h => by have := hd _ h; omega) (fun h => by have := hd _ h; omega)

/-- Strengths after deleting a larger subset from j than from k.
The condition N < |z−v| on D includes the site v itself as a
forbidden deletion. -/
theorem MarkSite.erase (q : MarkSite S γ M N R j k v)
    (A D : Set S) (ha : A ⊆ D) (hd : ∀ z ∈ D, N < radiusAt S v.val z) :
    (∀ e, 0 ≤ eraseSites (spinGraph S) D j e) ∧
    eraseSites (spinGraph S) D j ≤ eraseSites (spinGraph S) A k ∧
    (∀ e, eraseSites (spinGraph S) A k e ≤ γ) ∧
    (∀ e, radiusAt S v.val ((spinGraph S).left e) < N →
      eraseSites (spinGraph S) D j e = γ) := by
  refine ⟨eraseSites_nonneg _ _ _ q.lower,?_,?_,?_⟩
  · intro e
    by_cases he : incident (spinGraph S) D e
    · rw [show eraseSites _ D j e = 0 by simp [eraseSites,eraseBonds,replaceOn,he]]
      exact eraseSites_nonneg _ _ _ q.k_nonneg _
    have he' : ¬incident (spinGraph S) A e := fun h =>
      he (h.imp (fun h' => ha h') (fun h' => ha h'))
    simpa [eraseSites,eraseBonds,replaceOn,he,he'] using q.le e
  · intro e
    by_cases he : incident (spinGraph S) A e
    · simpa [eraseSites,eraseBonds,replaceOn,he] using (q.k_nonneg e).trans (q.upper e)
    · simpa [eraseSites,eraseBonds,replaceOn,he] using q.upper e
  · intro e he
    simp [eraseSites,eraseBonds,replaceOn,untouched_at_mark hd e he,q.free e he]


theorem MarkSite.later_restore (q : MarkSite S γ M N R j k v)
    (g : MarkScale β γ B C s M m N R)
    (A D : Set S) (ha : A ⊆ D) (hd : ∀ z ∈ D, N < radiusAt S v.val z) :
    Restore (spinGraph S) (eraseSites (spinGraph S) A k) (eraseSites (spinGraph S) D j)
      (fun e => ¬markWindow S v m e) (gapError B C m N) ∧
    Restore (spinGraph S) (fun _ => γ) (eraseSites (spinGraph S) D j)
      (fun e => ¬markWindow S v m e) (gapError B C m N) := by
  obtain ⟨hn,hl,hu,hf⟩ := q.erase A D ha hd
  have hs : SpansGap (spinGraph S) (radiusAt S v.val) m N
      (fun e => ¬markWindow S v m e)
      (fun e => N ≤ radiusAt S v.val ((spinGraph S).left e)) :=
    Or.inl ⟨fun _ he => not_lt.mp (fun h => he (Or.inl h)),fun _ he => he⟩
  constructor
  · exact g.displaced.restore S v.val _ _ _ _ hn hl (fun e => (hu e).trans g.upper)
      (fun e he => le_antisymm (hl e) ((hu e).trans_eq (hf e (lt_of_not_ge he)).symm)) hs
  · exact g.displaced.restore S v.val _ _ _ _ hn (fun e => (hl e).trans (hu e))
      (fun _ => g.upper) (fun e he => hf e (lt_of_not_ge he)) hs

end
end IsingLattice
