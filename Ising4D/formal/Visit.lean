import Ising4D.formal.WeightedSwitch
import Mathlib.Logic.Relation

/-!
# Paths, switching inside a common region, and the one-visit identity

Paths use only bonds with positive total count. They can be constrained to
avoid a forbidden set I. A vertex is joined to itself even if it is isolated.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset

variable {E V : Type*}

/-- S is a union of components using positive bonds outside I. -/
def ClosedFor (G : Bonds E V) (N : Counts E) (I : E → Prop) (S : V → Prop) : Prop :=
  ∀ e, 0 < N e → ¬ I e → (S (G.left e) ↔ S (G.right e))

def Joins (G : Bonds E V) (N : Counts E) (I : E → Prop) (a b : V) : Prop :=
  ∀ S, ClosedFor G N I S → (S a ↔ S b)

abbrev Joined (G : Bonds E V) (N : Counts E) (a b : V) :=
  Joins G N (fun _ => False) a b

def Along (G : Bonds E V) (N : Counts E) (I : E → Prop) (a b : V) : Prop :=
  ∃ e, 0 < N e ∧ ¬ I e ∧
    ((a = G.left e ∧ b = G.right e) ∨ (a = G.right e ∧ b = G.left e))

theorem joins_iff_path (G : Bonds E V) (N : Counts E) (I : E → Prop) (a b : V) :
    Joins G N I a b ↔ Relation.ReflTransGen (Along G N I) a b := by
  constructor
  · intro h
    have hc : ClosedFor G N I (Relation.ReflTransGen (Along G N I) a) := by
      intro e he hi
      exact ⟨fun p => p.tail ⟨e,he,hi,Or.inl ⟨rfl,rfl⟩⟩,
        fun p => p.tail ⟨e,he,hi,Or.inr ⟨rfl,rfl⟩⟩⟩
    exact (h _ hc).mp .refl
  · intro h S hS
    induction h with
    | refl => rfl
    | tail _ h ih =>
      apply ih.trans
      rcases h with ⟨e,he,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact hS e he hi
      · exact (hS e he hi).symm

theorem Joins.refl (G : Bonds E V) (N : Counts E) (I : E → Prop) (a : V) :
    Joins G N I a a := fun _ _ => Iff.rfl

theorem Joins.symm {G : Bonds E V} {N : Counts E} {I : E → Prop} {a b : V}
    (h : Joins G N I a b) : Joins G N I b a := fun S hS => (h S hS).symm

theorem Joins.trans {G : Bonds E V} {N : Counts E} {I : E → Prop} {a b c : V}
    (h : Joins G N I a b) (h' : Joins G N I b c) : Joins G N I a c :=
  fun S hS => (h S hS).trans (h' S hS)

theorem Joins.mono {G : Bonds E V} {N M : Counts E} {I : E → Prop} {a b : V}
    (h : Joins G N I a b) (hNM : N ≤ M) : Joins G M I a b :=
  fun S hS => h S fun e he hi => hS e (he.trans_le (hNM e)) hi

theorem Joins.edge (G : Bonds E V) (N : Counts E) (I : E → Prop)
    (e : E) (he : 0 < N e) (hi : ¬ I e) :
    Joins G N I (G.left e) (G.right e) := fun _ hS => hS e he hi

variable [Fintype E] [DecidableEq V]

omit [Fintype E] in
theorem endpoint_bit (G : Bonds E V) (e : E) (v : V) (k : Fin 2) :
    (if v = G.left e ∨ v = G.right e then k else 0) =
      (if v = G.left e then k else 0) + (if v = G.right e then k else 0) := by
  by_cases h : v = G.left e
  · subst v
    simp [G.ne e]
  · simp [h]

theorem bit_twice (x : Fin 2) : x + x = 0 := by
  simpa using bit_cancel 0 x

/-- Every component has an even number of odd vertices. -/
theorem even_on_closed [Fintype V] (G : Bonds E V) (n : Counts E)
    (S : V → Prop) [DecidablePred S] (hS : ClosedFor G n (fun _ => False) S) :
    (∑ v ∈ univ.filter S, G.boundary n v) = 0 := by
  have hv (v : V) : G.boundary n v = ∑ e, ((if v = G.left e then (n e : Fin 2) else 0)
      + (if v = G.right e then (n e : Fin 2) else 0)) := by
    rw [Bonds.boundary, Bonds.inc, sum_filter]
    exact sum_congr rfl fun e _ => endpoint_bit G e v _
  simp_rw [hv]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  by_cases he : 0 < n e
  · have h := hS e he (by simp)
    simp only [mem_filter, mem_univ, true_and, h]
    split
    · exact bit_twice _
    · simp
  · simp [Nat.eq_zero_of_not_pos he]

theorem source_joined [Fintype V] (G : Bonds E V) (n : Counts E) (a b : V)
    (h : G.boundary n = pair a b) : Joined G n a b := by
  classical
  intro S hS
  have hz := even_on_closed G n S hS
  rw [h] at hz
  simp only [pair, Pi.add_apply, site, sum_add_distrib, sum_ite_eq', mem_filter,
    mem_univ, true_and] at hz
  by_cases ha : S a <;> by_cases hb : S b <;> simp_all

/-- One prescribed copy of a positive bond changes precisely its two ends. -/
theorem movable_edge (G : Bonds E V) (N : Counts E) (I : E → Prop)
    (e : E) (he : 0 < N e) (hi : ¬ I e) :
    Movable G I (fun _ => False) (pair (G.left e) (G.right e)) N := by
  classical
  let u : Copies N := ⟨e, ⟨0, he⟩⟩
  refine ⟨site u, ?_, ?_, fun _ h => h.elim⟩
  · funext v
    simp only [Graph.boundary, site, sum_ite_eq', Bonds.mem_unroll_inc, u,
      pair, Pi.add_apply]
    exact endpoint_bit G e v 1
  · intro w hw
    have hw' : w ≠ u := fun h => hi (by change I u.1; rw [← h]; exact hw)
    simp [site, hw']

theorem Movable.chain {G : Bonds E V} {N : Counts E} {I : E → Prop} {a b c : V}
    (h : Movable G I (fun _ => False) (pair a b) N)
    (h' : Movable G I (fun _ => False) (pair b c) N) :
    Movable G I (fun _ => False) (pair a c) N := by
  obtain ⟨s,hs,hi,_⟩ := h
  obtain ⟨t,ht,hj,_⟩ := h'
  refine ⟨s+t, by rw [boundary_add, hs, ht, pair_chain], ?_, fun _ h => h.elim⟩
  intro u hu
  rw [Pi.add_apply, hi u hu, hj u hu, add_zero]

theorem movable_of_joins (G : Bonds E V) (N : Counts E) (I : E → Prop)
    (a b : V) (h : Joins G N I a b) :
    Movable G I (fun _ => False) (pair a b) N := by
  let S := fun v => Movable G I (fun _ => False) (pair a v) N
  have ha : S a := by
    refine ⟨0, ?_, fun _ _ => rfl, fun _ h => h.elim⟩
    funext v
    simp [Graph.boundary]
  have hS : ClosedFor G N I S := by
    intro e he hi
    have hf := movable_edge G N I e he hi
    have hr := hf
    rw [pair_comm] at hr
    exact ⟨fun h => Movable.chain h hf, fun h => Movable.chain h hr⟩
  exact (h S hS).mp ha

theorem movable_iff_joins [Fintype V] (G : Bonds E V) (N : Counts E) (I : E → Prop)
    (a b : V) :
    Movable G I (fun _ => False) (pair a b) N ↔ Joins G N I a b := by
  refine ⟨?_, movable_of_joins G N I a b⟩
  rintro ⟨t, ht, hi, _⟩ S hS
  rw [Bonds.unroll_boundary] at ht
  apply source_joined G (tally t) a b ht S
  intro e he _
  apply hS e (he.trans_le (tally_le t e))
  intro hei
  have hz (i : Fin (N e)) : t ⟨e,i⟩ = 0 := hi _ hei
  simp [tally, hz] at he

/-- A local path switch with both currents fixed everywhere outside the
common edges. The extra joint test can read all the uncoloured counts. -/
theorem path_switch (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (A B : Bits V) (a b : V) (F : Counts E → Counts E → ℝ)
    (hJK : ∀ e, ¬ I e → J e = K e)
    (hF : ∀ N x x', (∀ e, I e → x e = x' e) → F N x = F N x')
    {M : ℝ} (hBound : ∀ N n, |F N n| ≤ M) :
    pairW G J K A B (onTotal (fun N => Joins G N I a b) (fun n m => F (n+m) n)) =
      pairW G J K (A + pair a b) (B + pair a b)
        (onTotal (fun N => Joins G N I a b) (fun n m => F (n+m) n)) :=
  fixed_edge_switch G J K I A B (pair a b) _ F hJK hF hBound
    (fun N h => movable_of_joins G N I a b h)

/-- Finite-graph comparison in the large-component step of lem:neutral. -/
theorem local_path_bound (G : Bonds E V) (J K : E → ℝ) (I : E → Prop) (a b : V)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hJK : ∀ e, ¬ I e → J e = K e) :
    pairW G J K 0 0 (onTotal (fun N => Joins G N I a b) (fun _ _ => 1)) ≤
      correlation G J (pair a b) * correlation G K (pair a b) := by
  have h := path_switch G J K I 0 0 a b (fun _ _ => 1) hJK
    (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
  rw [zero_add] at h
  rw [h, ← pairW_one]
  apply pairW_mono G J K _ _ hJ hK (onTotal_one_bound _) (fun _ _ => le_of_eq abs_one)
  intro n m _ _
  exact (le_abs_self _).trans (onTotal_one_bound _ n m)

variable [Fintype V]

/-- Switching at u retains any bounded function of the entire sum. -/
theorem weighted_visit (G : Bonds E V) (J : E → ℝ) (a x u : V)
    (F : Counts E → ℝ) {M : ℝ} (hF : ∀ N, |F N| ≤ M) :
    pairW G J J (pair a x) 0
      (onTotal (fun N => Joined G N a u) (fun n m => F (n+m))) =
      pairW G J J (pair a u) (pair u x) (fun n m => F (n+m)) := by
  have h := path_switch G J J (fun _ => False) (pair a x) 0 u x
    (fun N _ => F N) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun N _ => hF N)
  have hp : pair a x + pair u x = pair a u := by rw [pair_comm u x, pair_chain]
  rw [hp, zero_add] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine pairW_congr_sources _ _ _ _ _ fun n m hn _ => ?_
    have ha := (source_joined G n a x hn).mono (show n ≤ n+m from le_self_add)
    have he : Joined G (n+m) a u ↔ Joined G (n+m) u x :=
      ⟨fun hu => hu.symm.trans ha, fun hu => ha.trans hu.symm⟩
    classical
    exact if_congr he rfl rfl
  · refine pairW_congr_sources _ _ _ _ _ fun n m _ hm => ?_
    have hux := (source_joined G m u x hm).mono (show m ≤ n+m from le_add_self)
    exact if_pos hux

/-- Eq. (one), with arbitrary coincidences and no positivity hypothesis on
the pair partition function. -/
theorem one_visit (G : Bonds E V) (J : E → ℝ) (a x u : V) :
    pairW G J J (pair a x) 0
      (onTotal (fun N => Joined G N a u) (fun _ _ => 1)) =
      correlation G J (pair a u) * correlation G J (pair u x) := by
  rw [weighted_visit G J a x u (fun _ => 1) (fun _ => le_of_eq abs_one)]
  exact pairW_one _ _ _ _ _

end

end IsingCurrent
