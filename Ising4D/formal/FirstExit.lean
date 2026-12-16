import Ising4D.formal.OddBond
import Ising4D.formal.Deletion
import Mathlib.Tactic.Ring

/-!
# A first-exit inequality for loss on a deterministic deleted set

Take two currents with sources xa and empty, on the full graph and the
complement of C respectively. The loss is exactly their mass of no path
from x to a off C, provided x itself survives. On that event one can
charge an odd first-current edge from the x-component off C into C.
We sum over every such edge and drop the path failure before changing
the marked count. The path to the near endpoint ignores this count.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

theorem joins_congr (G : Bonds E V) (N M : Counts E) (I : E → Prop) (a b : V)
    (h : ∀ e, ¬ I e → N e = M e) :
    Joins G N I a b ↔ Joins G M I a b := by
  constructor
  · intro p S hS
    exact p S fun e he hi => hS e ((h e hi) ▸ he) hi
  · intro p S hS
    exact p S fun e he hi => hS e ((h e hi).symm ▸ he) hi

theorem joins_off (G : Bonds E V) (N : Counts E) (C : Set V) (x u : V)
    (hx : x ∉ C) (h : Joins G N (incident G C) x u) : u ∉ C := by
  have hc : ClosedFor G N (incident G C) (· ∈ C) := by
    intro e _ hi
    exact ⟨fun hl => (hi (Or.inl hl)).elim, fun hr => (hi (Or.inr hr)).elim⟩
  exact mt (h _ hc).mpr hx

def parityCounts (n : Counts E) : Counts E :=
  fun e => if (n e : Fin 2) = 0 then 0 else 1

/-- One orientation of one bond. -/
def Oriented (G : Bonds E V) (e : E) (u v : V) : Prop :=
  (G.left e = u ∧ G.right e = v) ∨ (G.right e = u ∧ G.left e = v)

/-- Charge an oriented exit, with the near endpoint reachable off C and
the far endpoint in C. No condition on reaching the terminal a remains. -/
def exitCharge (G : Bonds E V) (C : Set V) (x : V) (e : E) (u v : V)
    (n m : Counts E) : ℝ :=
  if v ∈ C then countOdd e
    (onTotal (fun N => Joins G N (incident G C) x u) (fun _ _ => 1)) n m else 0

theorem exitCharge_bounds (G : Bonds E V) (C : Set V) (x : V) (e : E) (u v : V)
    (n m : Counts E) :
    0 ≤ exitCharge G C x e u v n m ∧ exitCharge G C x e u v n m ≤ 1 := by
  unfold exitCharge countOdd onTotal
  split_ifs <;> simp

theorem exitCharge_bound (G : Bonds E V) (C : Set V) (x : V) (e : E) (u v : V)
    (n m : Counts E) : |exitCharge G C x e u v n m| ≤ 1 := by
  obtain ⟨hn,hle⟩ := exitCharge_bounds G C x e u v n m
  rwa [abs_of_nonneg hn]

theorem ignores_incident (G : Bonds E V) (C : Set V) (x u : V) (e : E)
    (hi : incident G C e) :
    IgnoresBond e (onTotal (fun N => Joins G N (incident G C) x u) (fun _ _ => 1)) := by
  intro n n' m h
  have ha (f : E) (hf : ¬incident G C f) : (n+m) f = (n'+m) f := by
    have hne : f ≠ e := fun he => hf (he.symm ▸ hi)
    rw [Pi.add_apply, Pi.add_apply, h f hne]
  exact if_congr (joins_congr _ _ _ _ _ _ ha) rfl rfl

variable [Fintype E] [DecidableEq V]

theorem boundary_parityCounts (G : Bonds E V) (n : Counts E) :
    G.boundary (parityCounts n) = G.boundary n := by
  funext v
  refine sum_congr rfl fun e _ => ?_
  by_cases h : (n e : Fin 2) = 0
  · simp [parityCounts,h]
  · have h1 : (n e : Fin 2) = 1 := (show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ h
    simp [parityCounts,h1]

/-- Product of the two surviving correlations on this orientation, with
the target membership retained. -/
def exitCost (G : Bonds E V) (J : E → ℝ) (C : Set V) (x a u v : V) : ℝ :=
  if v ∈ C then correlation G J (pair v a) * remaining G J C x u else 0

/-- The first-current odd edges connect its source pair. The cut of the
x-component off C must therefore contain a charged edge. -/
theorem first_exit_exists [Fintype V] (G : Bonds E V) (C : Set V) (x a : V)
    (n m : Counts E) (hn : G.boundary n = pair x a) (hx : x ∉ C)
    (hf : ¬ Joins G (n+m) (incident G C) x a) :
    ∃ e, (n e : Fin 2) ≠ 0 ∧
      ((Joins G (n+m) (incident G C) x (G.left e) ∧ G.right e ∈ C) ∨
       (Joins G (n+m) (incident G C) x (G.right e) ∧ G.left e ∈ C)) := by
  by_contra h
  have hpath := source_joined G (parityCounts n) x a ((boundary_parityCounts _ _).trans hn)
  let S := Joins G (n+m) (incident G C) x
  have hc : ClosedFor G (parityCounts n) (fun _ => False) S := by
    intro e he _
    have ho : (n e : Fin 2) ≠ 0 := by intro hz; simp [parityCounts,hz] at he
    by_cases hi : incident G C e
    · constructor
      · intro hl
        have hr := hi.resolve_left (joins_off _ _ _ _ _ hx hl)
        exact (h ⟨e,ho,Or.inl ⟨hl,hr⟩⟩).elim
      · intro hr
        have hl := hi.resolve_right (joins_off _ _ _ _ _ hx hr)
        exact (h ⟨e,ho,Or.inr ⟨hr,hl⟩⟩).elim
    · have hp : 0 < n e := Nat.pos_of_ne_zero fun hz => ho (by rw [hz,Nat.cast_zero])
      have he' := Joins.edge G (n+m) (incident G C) e (hp.trans_le le_self_add) hi
      exact ⟨fun hl => hl.trans he',fun hr => hr.trans he'.symm⟩
  exact hf ((hpath S hc).mp (Joins.refl _ _ _ _))

/-- Turn the existence argument into a sum before changing a marked count. -/
theorem first_exit_sum [Fintype V] (G : Bonds E V) (C : Set V) (x a : V)
    (n m : Counts E) (hn : G.boundary n = pair x a) (hx : x ∉ C) :
    onTotal (fun N => ¬Joins G N (incident G C) x a) (fun _ _ => 1) n m ≤
      ∑ e, (exitCharge G C x e (G.left e) (G.right e) n m +
            exitCharge G C x e (G.right e) (G.left e) n m) := by
  have hpos (e : E) (_ : e ∈ univ) :
      0 ≤ exitCharge G C x e (G.left e) (G.right e) n m +
          exitCharge G C x e (G.right e) (G.left e) n m :=
    add_nonneg (exitCharge_bounds _ _ _ _ _ _ _ _).1 (exitCharge_bounds _ _ _ _ _ _ _ _).1
  by_cases hf : Joins G (n+m) (incident G C) x a
  · rw [onTotal, if_neg (not_not.mpr hf)]
    exact sum_nonneg hpos
  rw [onTotal, if_pos hf]
  obtain ⟨e,ho,h⟩ := first_exit_exists G C x a n m hn hx hf
  apply le_trans _ (single_le_sum hpos (mem_univ e))
  rcases h with ⟨hl,hr⟩|⟨hr,hl⟩
  · apply le_add_of_le_of_nonneg _ (exitCharge_bounds _ _ _ _ _ _ _ _).1
    simp only [exitCharge, if_pos hr, countOdd, if_pos ho, onTotal, if_pos hl, le_refl]
  · apply le_add_of_nonneg_of_le (exitCharge_bounds _ _ _ _ _ _ _ _).1
    simp only [exitCharge, if_pos hl, countOdd, if_pos ho, onTotal, if_pos hr, le_refl]

theorem pairW_finset_sum {α : Type*} (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (s : Finset α) (F : α → Counts E → Counts E → ℝ)
    (h : ∀ i ∈ s, ∃ M, ∀ n m, |F i n m| ≤ M) :
    pairW G J K A B (fun n m => ∑ i ∈ s, F i n m) =
      ∑ i ∈ s, pairW G J K A B (F i) := by
  have hs (i : α) (hi : i ∈ s) : Summable (pairTerm G J K A B (F i)) := by
    obtain ⟨_,hf⟩ := h i hi
    exact summable_pairTerm G J A K B _ hf
  unfold pairW pairRaw
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← Summable.tsum_finsetSum hs]
  simp only [pairTerm, mul_sum]

omit [Fintype E] in
theorem exit_source (x a u v : V) :
    pair x a + pair u v + pair x u = pair v a := by
  have h : pair x a + pair u v + pair x u =
      pair v a + pair x u + pair x u := by unfold pair; ac_rfl
  rw [h, CurrentSwitch.add_cancel]

/-- Replacing odd by even counts, dropping the even condition and then
switching the path off C gives one hyperbolic tangent per charged bond. -/
theorem exitCharge_le (G : Bonds E V) (J : E → ℝ) (C : Set V) (x a : V)
    (e : E) (u v : V) (hJ : ∀ f, 0 ≤ J f) (hx : x ∉ C) (ho : Oriented G e u v) :
    pairW G J (eraseSites G C J) (pair x a) 0 (exitCharge G C x e u v) ≤
      Real.tanh (J e) * exitCost G J C x a u v := by
  let K := eraseSites G C J
  let I := incident G C
  let P := fun N => Joins G N I x u
  let F := onTotal P (fun _ _ => 1)
  have hK := eraseSites_nonneg G C J hJ
  by_cases hv : v ∈ C
  swap
  · simp [pairW_eq_tsum, exitCharge, exitCost, hv]
  by_cases hu : u ∈ C
  · have hn (N) : ¬Joins G N (incident G C) x u :=
      fun h => joins_off _ _ _ _ _ hx h hu
    simp [pairW_eq_tsum, exitCharge, countOdd, onTotal, hn, exitCost,
      remaining_of_deleted G J C x u (Or.inr hu)]
  have hi : I e := by
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr hv
    · exact Or.inl hv
  have he : pair (G.left e) (G.right e) = pair u v := by
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact pair_comm _ _
  have hcharge : exitCharge G C x e u v = countOdd e F :=
    funext fun _ => funext fun _ => if_pos hv
  rw [hcharge, odd_to_even G J K _ _ e F (ignores_incident G C x u e hi)
    (onTotal_one_bound P), he]
  apply mul_le_mul_of_nonneg_left _ (bond_tanh_nonneg _ (hJ e))
  have hpath : pairW G J K (pair x a + pair u v) 0 F =
      pairW G J K (pair v a) (pair x u) F := by
    have h := path_switch G J K I (pair x a + pair u v) 0 x u (fun _ _ => 1)
      (fun f hf => by
        have hf' : ¬ incident G C f := hf
        simp [K, eraseSites, eraseBonds, replaceOn, hf'])
      (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
    rw [exit_source, zero_add] at h
    exact h
  calc
    _ ≤ pairW G J K (pair x a + pair u v) 0 F := by
      apply pairW_mono G J K _ _ hJ hK (countEven_bound _ (onTotal_one_bound P))
        (onTotal_one_bound P)
      intro n m _ _
      unfold countEven
      split
      · exact le_rfl
      · unfold onTotal
        split <;> simp
    _ = pairW G J K (pair v a) (pair x u) F := hpath
    _ ≤ pairW G J K (pair v a) (pair x u) (fun _ _ => 1) := by
      apply pairW_mono _ _ _ _ _ hJ hK (onTotal_one_bound P) (fun _ _ => le_of_eq abs_one)
      exact fun n m _ _ => (le_abs_self _).trans (onTotal_one_bound P n m)
    _ = exitCost G J C x a u v := by
      rw [pairW_one, exitCost, if_pos hv, remaining, if_neg (not_or.mpr ⟨hx,hu⟩)]

variable [Fintype V]

theorem remaining_path (G : Bonds E V) (J : E → ℝ) (C : Set V) (x a : V)
    (hJ : ∀ e, 0 ≤ J e) (hx : x ∉ C) :
    remaining G J C x a =
      pairW G J (eraseSites G C J) (pair x a) 0
        (onTotal (fun N => Joins G N (incident G C) x a) (fun _ _ => 1)) := by
  by_cases ha : a ∈ C
  · have hn (N) : ¬ Joins G N (incident G C) x a :=
      fun h => joins_off _ _ _ _ _ hx h ha
    simp [remaining_of_deleted G J C x a (Or.inr ha), pairW_eq_tsum, onTotal, hn]
  rw [remaining, if_neg (not_or.mpr ⟨hx,ha⟩), eraseSites, eraseBonds_exact G J _ _ hJ]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  exact if_congr (movable_iff_joins _ _ _ _ _) rfl rfl

theorem loss_eq_failure (G : Bonds E V) (J : E → ℝ) (C : Set V) (x a : V)
    (hJ : ∀ e, 0 ≤ J e) (hx : x ∉ C) :
    correlation G J (pair x a) - remaining G J C x a =
      pairW G J (eraseSites G C J) (pair x a) 0
        (onTotal (fun N => ¬ Joins G N (incident G C) x a) (fun _ _ => 1)) := by
  have ht : pairW G J (eraseSites G C J) (pair x a) 0 (fun _ _ => 1) =
      correlation G J (pair x a) := by
    rw [pairW_one, correlation_zero _ _ (eraseSites_nonneg _ _ _ hJ), mul_one]
  rw [remaining_path _ _ _ _ _ hJ hx, sub_eq_iff_eq_add, ← ht,
    ← pairW_add _ _ _ _ _ _ _ (onTotal_one_bound _) (onTotal_one_bound _)]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  by_cases h : Joins G (n+m) (incident G C) x a <;> simp [onTotal,h]

/-- Deterministic first-exit inequality. Both orientations occur exactly
once, with no cost for a bond whose far endpoint lies outside C. -/
theorem first_exit (G : Bonds E V) (J : E → ℝ) (C : Set V) (x a : V)
    (hJ : ∀ e, 0 ≤ J e) :
    correlation G J (pair x a) - remaining G J C x a ≤
      (if x ∈ C then correlation G J (pair x a) else 0) +
      ∑ e, Real.tanh (J e) *
        (exitCost G J C x a (G.left e) (G.right e) +
         exitCost G J C x a (G.right e) (G.left e)) := by
  by_cases hx : x ∈ C
  · have hr (u : V) := remaining_of_deleted G J C x u (Or.inl hx)
    simp [hx, hr, exitCost]
  let K := eraseSites G C J
  let F := fun e => exitCharge G C x e (G.left e) (G.right e)
  let H := fun e => exitCharge G C x e (G.right e) (G.left e)
  let T := fun e n m => F e n m + H e n m
  have hT (e : E) (n m : Counts E) : |T e n m| ≤ 2 := by
    apply (abs_add_le _ _).trans
    simpa only [one_add_one_eq_two] using
      add_le_add (exitCharge_bound G C x e (G.left e) (G.right e) n m)
        (exitCharge_bound G C x e (G.right e) (G.left e) n m)
  have hsum (n m : Counts E) : |∑ e, T e n m| ≤ ∑ _e : E, (2 : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => hT e n m)
  rw [if_neg hx, zero_add, loss_eq_failure G J _ _ _ hJ hx]
  refine le_trans (pairW_mono _ _ _ _ _ hJ (eraseSites_nonneg _ _ _ hJ)
    (onTotal_one_bound _) hsum (fun n m hn _ => first_exit_sum G C x a n m hn hx)) ?_
  rw [pairW_finset_sum G J K _ _ univ T (fun e _ => ⟨2,hT e⟩)]
  refine sum_le_sum fun e _ => ?_
  rw [show T e = fun n m => F e n m + H e n m from rfl,
    pairW_add G J K _ _ (F e) (H e) (exitCharge_bound _ _ _ _ _ _)
      (exitCharge_bound _ _ _ _ _ _), mul_add]
  exact add_le_add (exitCharge_le G J C x a e _ _ hJ hx (Or.inl ⟨rfl,rfl⟩))
    (exitCharge_le G J C x a e _ _ hJ hx (Or.inr ⟨rfl,rfl⟩))

end
end IsingCurrent
