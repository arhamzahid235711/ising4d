import Ising4D.formal.Partition

/-!
# Deciding whether a total admits a tested toggle

The forced outer copies contribute their own boundary. After subtracting it
(modulo two), every component of the free copies must contain an even number
of residual sources. These conditions are sufficient. Outside the feasible
totals the two source classes have disjoint supports on the tested counts.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset

variable {E V : Type*} [Fintype E] [DecidableEq V]

/-- Equal tested counts in two source classes force a toggle at this total.
Only the red boundary is needed. On an outer bond take every copy. On all
other bonds take zero or one copy to implement the difference of parities. -/
theorem movable_of_matching (G : Bonds E V) (I O : E → Prop) (A D : Bits V)
    (n m n' m' : Counts E) (hIO : ∀ e, I e → ¬ O e) (hN : n+m = n'+m')
    (hn : G.boundary n = A) (hn' : G.boundary n' = A+D)
    (hi : ∀ e, I e → n e = n' e) (ho : ∀ e, O e → n e = m' e) :
    Movable G I O D (n+m) := by
  classical
  let t : Counts E := fun e => if O e then (n+m) e else
    ((n e : Fin 2) + (n' e : Fin 2)).val
  have hle : t ≤ n+m := by
    intro e
    by_cases he : O e
    · simp [t, he]
    simp only [t, if_neg he]
    by_cases hz : (n+m) e = 0
    · have h := congrFun hN e
      simp only [Pi.add_apply] at hz h
      have h1 : n e = 0 := by omega
      have h2 : n' e = 0 := by omega
      simp [Pi.add_apply, h1, h2]
    · have hv := ((n e : Fin 2) + (n' e : Fin 2)).isLt
      omega
  have ht : G.boundary t = G.boundary (n+n') := by
    have aux : ∀ a : Fin 2, (a.val : Fin 2) = a := by decide
    funext v
    refine sum_congr rfl fun e _ => ?_
    by_cases he : O e
    · simp only [t, if_pos he]
      rw [hN, Pi.add_apply, Pi.add_apply, ho e he, Nat.add_comm]
    · simp only [t, if_neg he, aux, Pi.add_apply, Nat.cast_add]
  apply (movable_iff_counts _ _ _ _ _).mpr
  refine ⟨t, hle, ?_, ?_, fun e he => if_pos he⟩
  · have ha : A + A = 0 := by simpa using CurrentSwitch.add_cancel 0 A
    rw [ht, Bonds.boundary_add, hn, hn', ← add_assoc, ha, zero_add]
  · intro e he
    simp [t, hIO e he, hi e he, bit_twice]

/-- Remove the forced outer copies first. -/
theorem movable_residual (G : Bonds E V) (I O : E → Prop) (D : Bits V) (N : Counts E)
    (hIO : ∀ e, I e → ¬ O e) :
    Movable G I O D N ↔ Movable G (fun e => I e ∨ O e) (fun _ => False)
      (D + G.boundary (replaceOn O 0 N)) N := by
  classical
  let p : Bits (Copies N) := fun u => if O u.1 then 1 else 0
  have hp : (G.unroll N).boundary p = G.boundary (replaceOn O 0 N) := by
    rw [Bonds.unroll_boundary]
    apply congrArg G.boundary
    funext e
    by_cases he : O e <;> simp [tally, p, replaceOn, he]
  constructor
  · rintro ⟨c,hc,hi,ho⟩
    refine ⟨c+p, by rw [boundary_add, hc, hp], ?_, fun _ h => h.elim⟩
    intro u h
    rcases h with h|h
    · simp [p, hi u h, hIO _ h]
    · simp [p, ho u h, h, bit_twice]
  · rintro ⟨c,hc,hi,_⟩
    refine ⟨c+p, by rw [boundary_add, hc, hp, CurrentSwitch.add_cancel], ?_, ?_⟩
    · intro u h
      simp [p, hi u (Or.inl h), hIO _ h]
    · intro u h
      simp [p, hi u (Or.inr h), h]

theorem Movable.add_free {G : Bonds E V} {I : E → Prop} {A B : Bits V} {N : Counts E}
    (ha : Movable G I (fun _ => False) A N) (hb : Movable G I (fun _ => False) B N) :
    Movable G I (fun _ => False) (A+B) N := by
  obtain ⟨s,hs,hi,_⟩ := ha
  obtain ⟨t,ht,hj,_⟩ := hb
  refine ⟨s+t, by rw [boundary_add, hs, ht], ?_, fun _ h => h.elim⟩
  intro u hu
  rw [Pi.add_apply, hi u hu, hj u hu, add_zero]

variable [Fintype V]

/-- Test all unions of components. This includes individual components and
isolated vertices. -/
def EvenSource (G : Bonds E V) (N : Counts E) (I : E → Prop) (D : Bits V) : Prop :=
  ∀ S, ClosedFor G N I S → (∑ v, cut S D v) = 0

omit [Fintype E] [DecidableEq V] in
theorem EvenSource.add {G : Bonds E V} {N : Counts E} {I : E → Prop} {A B : Bits V}
    (ha : EvenSource G N I A) (hb : EvenSource G N I B) :
    EvenSource G N I (A+B) := by
  intro S hS
  have h (v : V) : cut S (A+B) v = cut S A v + cut S B v := by
    by_cases hv : S v <;> simp [cut, hv]
  simp_rw [h]
  rw [sum_add_distrib, ha _ hS, hb _ hS, add_zero]

theorem even_of_movable {G : Bonds E V} {N : Counts E} {I : E → Prop} {D : Bits V}
    (h : Movable G I (fun _ => False) D N) : EvenSource G N I D := by
  classical
  obtain ⟨t,hle,hb,hi,_⟩ := (movable_iff_counts _ _ _ _ _).mp h
  intro S hS
  have hc : ClosedFor G t (fun _ => False) S := by
    intro e he _
    exact hS e (he.trans_le (hle e)) (fun h => he.ne' (hi e h))
  rw [← hb]
  simpa only [sum_filter, cut] using even_on_closed G t S hc

/-- Pair off two odd vertices in a single component, switch along a path,
and recurse with a strictly smaller set of possible sources. -/
theorem movable_of_even {G : Bonds E V} {N : Counts E} {I : E → Prop} {D : Bits V}
    (h : EvenSource G N I D) : Movable G I (fun _ => False) D N := by
  classical
  suffices hh : ∀ T : Finset V, ∀ A : Bits V, (∀ v, A v ≠ 0 → v ∈ T) →
      EvenSource G N I A → Movable G I (fun _ => False) A N by
    exact hh univ D (fun _ _ => mem_univ _) h
  intro T
  refine Finset.strongInductionOn T ?_
  intro U ih A hU he
  by_cases hz : A = 0
  · subst A
    refine ⟨0, ?_, fun _ _ => rfl, fun _ h => h.elim⟩
    funext v
    simp [Graph.boundary]
  obtain ⟨a,ha⟩ : ∃ a, A a ≠ 0 := by
    by_contra hn
    exact hz (funext fun a => Classical.byContradiction fun h => hn ⟨a,h⟩)
  let C := fun b => Joins G N I a b
  have haC : C a := Joins.refl _ _ _ _
  have hc : ClosedFor G N I C := by
    intro e hN hi
    have hedge := Joins.edge G N I e hN hi
    exact ⟨fun h => Joins.trans h hedge, fun h => Joins.trans h hedge.symm⟩
  obtain ⟨b,hba,hab,hb⟩ : ∃ b, b ≠ a ∧ C b ∧ A b ≠ 0 := by
    by_contra hn
    have hsum := he C hc
    rw [sum_eq_single a] at hsum
    · exact ha (by simpa [cut, haC] using hsum)
    · intro b _ hba
      by_cases hCb : C b
      · have h0 : A b = 0 := Classical.byContradiction fun h => hn ⟨b,hba,hCb,h⟩
        simp [cut, h0]
      · simp [cut, hCb]
    · simp
  have hm := movable_of_joins G N I a b hab
  have h' (v : V) (hv : (A + pair a b) v ≠ 0) : v ∈ U.erase a := by
    have hva : v ≠ a := by
      intro hva
      subst v
      have aux : ∀ k : Fin 2, k ≠ 0 → k = 1 := by decide
      exact hv (by simp [pair, site, hba.symm, aux _ ha, bit_twice])
    refine mem_erase.mpr ⟨hva, hU v ?_⟩
    by_cases hvb : v = b
    · exact hvb.symm ▸ hb
    · simpa [pair, site, hva, hvb] using hv
  have hrest := ih (U.erase a) (erase_ssubset (hU a ha)) (A + pair a b) h'
    (he.add (even_of_movable hm))
  simpa only [CurrentSwitch.add_cancel] using hrest.add_free hm

/-- Necessary and sufficient test for eq:testedtoggle. -/
theorem toggle_criterion (G : Bonds E V) (I O : E → Prop) (D : Bits V) (N : Counts E)
    (hIO : ∀ e, I e → ¬ O e) :
    Movable G I O D N ↔ EvenSource G N (fun e => I e ∨ O e)
      (D + G.boundary (replaceOn O 0 N)) :=
  (movable_residual G I O D N hIO).trans ⟨even_of_movable, movable_of_even⟩

end
end IsingCurrent
