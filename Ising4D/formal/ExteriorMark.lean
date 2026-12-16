import Ising4D.formal.PriceSum
import Ising4D.formal.PriceMoment

/-!
# Viewing a local hit from the mark

Both rows see the same exterior deletion before either is sampled.
The displacement is measured from the mark. Only the two incident
pinned currents need comparison, both at the full normalisers.
-/

namespace IsingCurrent.Price
noncomputable section
open Finset Ordered HitSquare ConnectedHit Simultaneous
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
  {G : Bonds E V} {J U : E → ℝ} {a b v : V} {u h k : V → ℝ}
  {p q ε κ : ℝ} {O : E → Prop}

/-- The near-mark reading with no second observation at the remote
root. This saves a comparison and allows a mark close to the origin. -/
theorem Reversed.local (g : Reversed G U a v u O p ε)
    (r : Restore G U J (fun e => ¬ O e) κ) :
    ToMark G J U a v u O p 1 1 (ε+κ) := by
  suffices hx : ToMark G U U a v u O p 1 1 ε from
    hx.restore r (g.bound r.nonneg r.le) zero_le_one
  intro f ho hf
  obtain ⟨Y,hY⟩ := g.compare
  have h₁ := hY.from_mark g.nonneg g.weight g.pin_mass zero_le_one f ho hf
  simp only [one_mul,test_pin,pair_comm v a] at h₁
  rw [one_mul,one_mul]
  exact (inv_mul_le_iff₀ g.positive).mp h₁

theorem Reversed.view (g : Reversed G U a v u O p ε)
    (r : Restore G U J (fun e => ¬ O e) κ)
    (hε : 0 ≤ ε) (hh : Outgoing G U v h u O 1 ε) (I : E → Prop)
    (f : Set V → ℝ) (hf : ∀ H, 0 ≤ f H ∧ f H ≤ 1) :
    integral (markedLaw G J a v h I O) (fun z => f z.2.2) ≤
      p * (integral (remote G U v u u O) f + ((ε+κ)+(ε+κ))) := by
  have hm := two_marked G J U a v h u O p 1 1 _ _ r.nonneg g.nonneg
    hh.nonneg g.weight g.mass (hh.cap r.nonneg r.le) ⟨zero_le_one,le_rfl⟩
    g.positive.le (add_nonneg hε r.price_nonneg) (g.local r)
    (hh.from_mark hε g.weight r) f hf
  rw [markedLaw,later_test _ _ _ _ _ _ _ _ _ r.nonneg
    (fun H => (abs_of_nonneg (hf H).1).trans_le (hf H).2)]
  rw [eraseSites_empty,show terminalWeight h ∅ a = h by funext x; simp [terminalWeight]]
  simpa only [one_mul,mul_one] using hm

theorem pairAt_common (g : Reversed G U a v u O p ε) (g' : Reversed G U b v u O q ε)
    (r : Restore G U J (fun e => ¬ O e) κ)
    (hε : 0 ≤ ε) (hh : Outgoing G U v h u O 1 ε) (hk : Outgoing G U v k u O 1 ε)
    (T : Set V) (hv : v ∈ T) (ho : ∀ e, incident G Tᶜ e → O e) :
    pairAt G J a b h k ∅ T v ≤
      p * q * (pairInverse (remote G U v u u O) + 4*(ε+κ)) := by
  let I : E → Prop := fun _ => True
  let ν := remote G U v u u O
  let μ := markedLaw G J a v h I O
  let δ := (ε+κ)+(ε+κ)
  have hδ : 0 ≤ δ := add_nonneg (add_nonneg hε r.price_nonneg) (add_nonneg hε r.price_nonneg)
  have hu := remote_unit G U v u O g.nonneg g.weight g.mass
  have hm : ∑ t, μ t ≤ p := by
    rw [markedLaw_mass]
    simpa only [mul_one] using legs_cap g hh r.nonneg r.le
  let f := fun H => integral ν (price H)
  have hf (H) : 0 ≤ f H ∧ f H ≤ 1 :=
    integral_unit (remote_nonneg _ _ _ _ _ _ g.nonneg g.weight g.weight) hu (price_bounds H)
  have h₁ := g.view r hε hh I f hf
  have h₂ (t : View V) : integral (laterLaw G J b v k I O ∅ t) (fun z => price t.2.2 z.2.2)
      ≤ q * (f t.2.2 + δ) := by
    rw [laterLaw,Set.inter_empty]
    exact g'.view r hε hk I (price t.2.2) (price_bounds t.2.2)
  apply (pairAt_local G J a b v h k I O ∅ T hv ho r.nonneg hh.nonneg hk.nonneg).trans
  calc
    _ ≤ ∑ t, μ t * (q * (f t.2.2 + δ)) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h₂ t)
        (markedLaw_nonneg _ _ _ _ _ _ _ r.nonneg hh.nonneg _)
    _ = q * (integral μ (fun t => f t.2.2) + (∑ t, μ t)*δ) := by
      simp only [integral,sum_mul,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ q * (p * (pairInverse ν + δ) + p*δ) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_right hm hδ)) g'.positive.le
    _ = _ := by unfold δ ν; ring

end
end IsingCurrent.Price

namespace IsingLattice
noncomputable section
open Finset IsingCurrent Price
open scoped Classical

variable {S : Finset Site} {β γ B C ε : ℝ} {m N : ℕ} {a b v : S}
    {j : bonds S → ℝ} {h l : S → ℝ} {T : Set S}

/-- Local bound in a common graph without conditioning on the
probability of the deletion. The unnormalised denominator of both
pinned currents is visible in pairLeg. -/
theorem GapScale.pair_local (g : GapScale β B C m N)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (ht : γ ≤ β) (hε : 0 ≤ ε)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (hh : PalmRule S γ h) (hl : PalmRule S γ l)
    (hq : ∀ e, radiusAt S v.val ((spinGraph S).left e) < N → j e = γ)
    (ha : ReverseAt S γ a v m ε) (hb : ReverseAt S γ b v m ε)
    (hd : ReadsMark S v m T) :
    pairAt (spinGraph S) j a b h l ∅ T v ≤
      pairLeg γ a.val b.val v.val *
        (pairInverse (markRef S γ v m) + 4*(ε+gapError B C m N)) := by
  have h₁ : Restore (spinGraph S) (fun _ => γ) j (fun e => ¬markWindow S v m e)
      (gapError B C m N) := by
    apply g.restore S v.val _ _ _ (fun e => j e ≠ γ)
      hj hub (fun _ => ht) (fun _ he => not_not.mp he)
    exact Or.inl ⟨fun _ he => not_lt.mp (fun h => he (Or.inl h)),fun e he =>
      le_of_not_gt (fun h => he (hq e h))⟩
  exact pairAt_common ha hb h₁ hε (weighted_outgoing hγ hs v h hh.nonneg hh.le _ _)
    (weighted_outgoing hγ hs v l hl.nonneg hl.le _ _) T hd.mem hd.edges

end
end IsingLattice
