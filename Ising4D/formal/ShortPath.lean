import Ising4D.formal.SoftToggle
import Ising4D.formal.Neutral
import Ising4D.formal.Terminal

/-!
# The finite-window short-path bound

A path can revisit a charged vertex arbitrarily often. Taking its last
departure from the starting point at every step pays for each such
vertex at most once. Its existence supplies a witness for a total event
only. SoftToggle chooses one toggle for that whole total.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- Peel the last departure from the initial point of a nontrivial
path. All later departures are available even with a removed. -/
theorem last_departure [DecidableEq V] (R : V → V → Prop) (S : Finset V)
    {a b : V} (h : Relation.ReflTransGen (fun u v => R u v ∧ u ∈ S) a b) :
    a = b ∨ ∃ c, R a c ∧ a ∈ S ∧
      Relation.ReflTransGen (fun u v => R u v ∧ u ∈ S.erase a) c b := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b d _ q ih =>
    rcases eq_or_ne b a with rfl|hne
    · exact Or.inr ⟨d, q.1, q.2, .refl⟩
    · rcases ih with h|⟨c, hc, ha, p⟩
      · exact (hne h.symm).elim
      · exact Or.inr ⟨c, hc, ha, p.tail ⟨q.1, mem_erase.mpr ⟨hne, q.2⟩⟩⟩

variable [Fintype E]

theorem toggleCost_add {f : E → ℝ} (hf : ∀ e, 0 ≤ f e)
    {N : Counts E} (t u : Bits (Copies N)) :
    toggleCost f (t+u) ≤ toggleCost f t + toggleCost f u := by
  rw [toggleCost, toggleCost, toggleCost, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have bits : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases bits (t x) with h|h <;> rcases bits (u x) with k|k <;>
    simp [h,k,bit_twice,add_nonneg (hf x.1) (hf x.1)]

variable [DecidableEq V]

theorem CheapToggle.chain {G : Bonds E V} {N : Counts E} {a b c : V} {f : E → ℝ}
    {s r : ℝ} (h : CheapToggle G (pair a b) f s N)
    (h' : CheapToggle G (pair b c) f r N) (hf : ∀ e, 0 ≤ f e) :
    CheapToggle G (pair a c) f (s+r) N := by
  obtain ⟨t, ht, hc⟩ := h
  obtain ⟨u, hu, hc'⟩ := h'
  exact ⟨t+u, by rw [boundary_add, ht, hu, pair_chain],
    (toggleCost_add hf t u).trans (add_le_add hc hc')⟩

theorem cheap_edge (G : Bonds E V) (N : Counts E) (f : E → ℝ) (e : E)
    (he : 0 < N e) {r : ℝ} (hr : f e ≤ r) :
    CheapToggle G (pair (G.left e) (G.right e)) f r N := by
  let u : Copies N := ⟨e, ⟨0, he⟩⟩
  refine ⟨site u, ?_, ?_⟩
  · funext v
    simp only [Graph.boundary, site, sum_ite_eq', Bonds.mem_unroll_inc, u,
      pair, Pi.add_apply]
    exact endpoint_bit G e v 1
  · rw [toggleCost, sum_eq_single u]
    · simpa [site, u] using hr
    · intro w _ hw
      simp [site, hw]
    · simp

/-- An arbitrary nonnegative departure budget bounds the total cost,
even if the original path visits a vertex repeatedly. -/
theorem cheap_of_departures (G : Bonds E V) (N : Counts E)
    (R : V → V → Prop) (f : E → ℝ) (p : V → ℝ)
    (hf : ∀ e, 0 ≤ f e) (hp : ∀ v, 0 ≤ p v)
    (hR : ∀ u v, R u v → CheapToggle G (pair u v) f (p u) N)
    (S : Finset V) (a b : V)
    (h : Relation.ReflTransGen (fun u v => R u v ∧ u ∈ S) a b) :
    CheapToggle G (pair a b) f (∑ v ∈ S, p v) N := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases last_departure R S h with hself|⟨c,hc,ha,hrest⟩
    · subst b
      refine ⟨0, ?_, ?_⟩
      · funext v
        simp [Graph.boundary]
      · simpa [toggleCost] using (sum_nonneg (s := S) (fun v _ => hp v))
    · have ht := (hR a c hc).chain (ih (S.erase a) (erase_ssubset ha) c hrest) hf
      rwa [add_comm, sum_erase_add S p ha] at ht

/-- Cost s on bonds internal to U, zero elsewhere. -/
def windowCost (G : Bonds E V) (U : Finset V) (s : ℝ) (e : E) : ℝ :=
  if G.left e ∈ U ∧ G.right e ∈ U then s else 0

omit [Fintype E] in
theorem windowCost_nonneg (G : Bonds E V) (U : Finset V) {s : ℝ} (hs : 0 ≤ s) (e : E) :
    0 ≤ windowCost G U s e := by
  unfold windowCost
  split <;> simp [hs]

/-- An a-z path supported on a set meeting U in at most r sites.
The two endpoints are explicitly included even for a trivial path. -/
def WindowPath (G : Bonds E V) (N : Counts E) (U : Finset V) (r : ℝ) (a z : V) : Prop :=
  ∃ S : Set V, a ∈ S ∧ z ∈ S ∧ windowCount U S ≤ r ∧ Joins G N (incident G Sᶜ) a z

omit [Fintype E] [DecidableEq V] in
theorem WindowPath.mono {G : Bonds E V} {n N : Counts E} {U : Finset V} {r : ℝ} {a z : V}
    (h : WindowPath G n U r a z) (hn : n ≤ N) : WindowPath G N U r a z := by
  obtain ⟨S, ha, hz, hS, hj⟩ := h
  exact ⟨S, ha, hz, hS, hj.mono hn⟩

variable [Fintype V]

theorem windowPath_cheap (G : Bonds E V) (N : Counts E) (U : Finset V)
    (s r : ℝ) (a z : V) (hs : 0 ≤ s) (h : WindowPath G N U r a z) :
    CheapToggle G (pair a z) (windowCost G U s) (s*r) N := by
  obtain ⟨S, _, _, hS, hj⟩ := h
  let p := fun v => if v ∈ U ∧ v ∈ S then s else 0
  let R := Along G N (incident G Sᶜ)
  have hp (v : V) : 0 ≤ p v := by unfold p; split <;> simp [hs]
  have hR (u v : V) (h : R u v) :
      CheapToggle G (pair u v) (windowCost G U s) (p u) N := by
    obtain ⟨e, he, hi, hdir⟩ := h
    rcases hdir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply cheap_edge _ _ _ _ he
      unfold windowCost
      split
      next hm =>
        have hl : G.left e ∈ S := by_contra fun h => hi (Or.inl h)
        exact le_of_eq (if_pos (And.intro hm.1 hl)).symm
      · exact hp _
    · rw [pair_comm]
      apply cheap_edge _ _ _ _ he
      unfold windowCost
      split
      next hm =>
        have hr : G.right e ∈ S := by_contra fun h => hi (Or.inr h)
        exact le_of_eq (if_pos (And.intro hm.2 hr)).symm
      · exact hp _
  have hs' : ∑ v, p v ≤ s*r := by
    have he : ∑ v, p v = s * windowCount U S := by
      rw [windowCount, mul_sum, ← sum_subset (f := p) (subset_univ U)]
      · apply sum_congr rfl
        intro v hv
        simp [p, hv]
      · intro v _ hv
        simp [p, hv]
    rw [he]
    exact mul_le_mul_of_nonneg_left hS hs
  have hp' : Relation.ReflTransGen (fun u v => R u v ∧ u ∈ univ) a z :=
    Relation.ReflTransGen.mono (fun u _ h => ⟨h, mem_univ u⟩)
      ((joins_iff_path _ _ _ _ _).mp hj)
  obtain ⟨t, ht, hc⟩ := cheap_of_departures G N R _ p (windowCost_nonneg G U hs) hp hR
    univ a z hp'
  exact ⟨t, ht, hc.trans hs'⟩


omit [Fintype V] in
theorem pairW_first_test (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (F : Counts E → ℝ) {M : ℝ} (hF : ∀ n, |F n| ≤ M) :
    pairW G J K A B (fun n _ => F n) = observe G J A F * correlation G K B := by
  rw [pairW, ← observedRaw_mul_Z G J A K B F hF, observe, correlation, div_mul_div_comm]

/-- Equation (softsingle). We enlarge the path event to the cheap-toggle
event before using the common involution. -/
theorem short_path (G : Bonds E V) (J : E → ℝ) (U : Finset V) (s r : ℝ)
    (a y z : V) (hJ : ∀ e, 0 ≤ J e) (hs : 0 ≤ s) :
    observe G J (pair a y) (fun n => if WindowPath G n U r a z then 1 else 0) ≤
      Real.exp (s*r) * correlation G (soften J (windowCost G U s)) (pair a z) *
        correlation G J (pair z y) := by
  let f := windowCost G U s
  let K := soften J f
  let F := fun n => if WindowPath G n U r a z then (1 : ℝ) else 0
  have hF (n : Counts E) : |F n| ≤ 1 := by unfold F; split <;> simp
  have hK : ∀ e, 0 ≤ K e := soften_nonneg f hJ
  have hb := cheap_toggle_bound G J K f (pair a y) 0 (pair a z) (s*r) hJ hK
    (soften_comparable hJ (windowCost_nonneg G U hs))
  have hp : pair a y + pair a z = pair z y := by
    rw [add_comm, pair_comm a z, pair_chain]
  rw [hp, zero_add, mul_comm (correlation G J _), ← mul_assoc] at hb
  have he := pairW_first_test G J K (pair a y) 0 F hF
  rw [correlation_zero G K hK, mul_one] at he
  refine le_trans (le_of_eq he.symm) (le_trans ?_ hb)
  apply pairW_mono G J K _ _ hJ hK (fun n _ => hF n) (onTotal_one_bound _)
  intro n m _ _
  unfold F onTotal
  split
  next h =>
    rw [if_pos (windowPath_cheap G (n+m) U s r a z hs (h.mono le_self_add))]
  · split <;> simp

/-- A fully occupied source pair has a path supported on its own
component, with no assumption on the other colours. -/
theorem source_window_path (G : Bonds E V) (n : Counts E) (U : Finset V)
    (r : ℝ) (a z : V) (hn : G.boundary n = pair a z)
    (h : windowCount U (localCluster G n (fun _ => False) a) ≤ r) :
    WindowPath G n U r a z := by
  have hj := source_joined G n a z hn
  exact ⟨_, Joins.refl _ _ _ _, hj, h,
    joins_of_miss G n _ a z disjoint_compl_right hj⟩

/-- Equation (softmark). We keep the size test in the equal-coupling
visit switch and then use only one of the two resulting arms. -/
theorem short_mark (G : Bonds E V) (J : E → ℝ) (U : Finset V) (s r : ℝ)
    (a y z : V) (hJ : ∀ e, 0 ≤ J e) (hs : 0 ≤ s) :
    pairW G J J (pair a y) 0 (onTotal (fun N => Joined G N a z)
      (fun n m => if windowCount U (localCluster G (n+m) (fun _ => False) a) ≤ r
        then 1 else 0)) ≤
      Real.exp (s*r) * correlation G (soften J (windowCost G U s)) (pair a z) *
        correlation G J (pair z y) := by
  let F := fun N => if windowCount U (localCluster G N (fun _ => False) a) ≤ r
    then (1 : ℝ) else 0
  let H := fun n => if WindowPath G n U r a z then (1 : ℝ) else 0
  have hF (N : Counts E) : |F N| ≤ 1 := by unfold F; split <;> simp
  have hH (n : Counts E) : |H n| ≤ 1 := by unfold H; split <;> simp
  rw [weighted_visit G J a y z F hF]
  have hb := short_path G J U s r a z z hJ hs
  rw [pair_self, correlation_zero G J hJ, mul_one] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (correlation_nonneg G J _ hJ))
  rw [← pairW_first_test G J J (pair a z) (pair z y) H hH]
  apply pairW_mono G J J _ _ hJ hJ (fun n m => hF (n+m)) (fun n _ => hH n)
  intro n m hn _
  dsimp only [F, H]
  split
  next hc =>
    have hsub : localCluster G n (fun _ => False) a ⊆
        localCluster G (n+m) (fun _ => False) a :=
      fun _ hj => Joins.mono hj le_self_add
    rw [if_pos (source_window_path G n U r a z hn ((windowCount_mono U hsub).trans hc))]
  · split <;> simp


omit [Fintype V] in
/-- Union bound for tests on a single current. The covering condition is
needed only on currents with the indicated sources. -/
theorem observe_cover {α : Type*} (G : Bonds E V) (J : E → ℝ) (A : Bits V)
    (P : Finset α) (H : Counts E → Prop) (F : α → Counts E → Prop)
    (hJ : ∀ e, 0 ≤ J e) (hc : ∀ n, G.boundary n = A → H n → ∃ i ∈ P, F i n) :
    observe G J A (fun n => if H n then 1 else 0) ≤
      ∑ i ∈ P, observe G J A (fun n => if F i n then 1 else 0) := by
  have hs (i : α) (_ : i ∈ P) :
      Summable (fun n => W G J A n * (if F i n then 1 else 0)) :=
    summable_observe G J A _ (M := 1) (fun n => by by_cases h : F i n <;> simp [h])
  have ht : Summable (fun n => W G J A n * (if H n then 1 else 0)) :=
    summable_observe G J A _ (M := 1) (fun n => by by_cases h : H n <;> simp [h])
  simp only [observe_eq_tsum]
  rw [← Summable.tsum_finsetSum hs]
  apply ht.tsum_le_tsum _ (summable_sum hs)
  intro n
  by_cases hn : G.boundary n = A
  · have hpos (i : α) (_ : i ∈ P) :
        0 ≤ W G J A n * (if F i n then 1 else 0) :=
      mul_nonneg (W_nonneg G J A hJ n) (by split <;> simp)
    by_cases h : H n
    · obtain ⟨i, hi, hf⟩ := hc n hn h
      simpa only [if_pos h, if_pos hf] using single_le_sum hpos hi
    · rw [if_neg h, mul_zero]
      exact sum_nonneg hpos
  · simp [W, mass, hn]

/-- The set of possible marks may be any finite cross section. -/
theorem short_path_cover (G : Bonds E V) (J : E → ℝ) (U P : Finset V) (s r : ℝ)
    (a y : V) (H : Counts E → Prop) (hJ : ∀ e, 0 ≤ J e) (hs : 0 ≤ s)
    (hc : ∀ n, G.boundary n = pair a y → H n → ∃ z ∈ P, WindowPath G n U r a z) :
    observe G J (pair a y) (fun n => if H n then 1 else 0) ≤
      ∑ z ∈ P, Real.exp (s*r) * correlation G (soften J (windowCost G U s)) (pair a z) *
        correlation G J (pair z y) :=
  (observe_cover G J (pair a y) P H (fun z n => WindowPath G n U r a z) hJ hc).trans
    (sum_le_sum fun z _ => short_path G J U s r a y z hJ hs)

/-- Equation (softrow) for a single current. S is the deleted endpoint
mask. Graph deletions also enter through the actual coupling J. The
right-hand continuation may use an ambient graph L and the original
nonnegative terminal weight h. -/
theorem terminal_short_path (G : Bonds E V) (J L : E → ℝ) (S : Set V) (U P : Finset V)
    (s r : ℝ) (a : V) (h : V → ℝ) (H : V → Counts E → Prop)
    (hJ : ∀ e, 0 ≤ J e) (hL : J ≤ L) (hs : 0 ≤ s) (hh : ∀ y, 0 ≤ h y)
    (hc : ∀ y n, G.boundary n = pair a y → H y n → ∃ z ∈ P, WindowPath G n U r a z) :
    terminalObserve G J S a h (fun y n => if H y n then 1 else 0) ≤
      Real.exp (s*r) * ∑ z ∈ P, correlation G (soften J (windowCost G U s)) (pair a z) *
        terminalRow G L ∅ z h := by
  let d := fun z => Real.exp (s*r) * correlation G (soften J (windowCost G U s)) (pair a z)
  have hd (z : V) : 0 ≤ d z :=
    mul_nonneg (Real.exp_pos _).le (correlation_nonneg G _ _ (soften_nonneg _ hJ))
  rw [terminalObserve_eq_sum]
  calc
    _ ≤ ∑ y, terminalWeight h S a y * ∑ z ∈ P, d z * correlation G J (pair z y) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (short_path_cover G J U P s r a y (H y) hJ hs (hc y)) (terminalWeight_nonneg hh _ _ _)
    _ ≤ ∑ z ∈ P, d z * terminalRow G J ∅ z h := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro z _
      rw [terminalRow_eq_sum, mul_sum]
      apply sum_le_sum
      intro y _
      have hw : terminalWeight h S a y ≤ terminalWeight h ∅ z y := by
        by_cases hw' : a ∈ S ∨ y ∈ S <;> simp [terminalWeight, hw', hh]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hw (correlation_nonneg G J _ hJ)) (hd _)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      rw [← mul_assoc (Real.exp _)]
      exact mul_le_mul_of_nonneg_left
        (terminalRow_mono G L J ∅ ∅ z h hJ hL (Set.Subset.refl _) hh) (hd z)

end
end IsingCurrent
