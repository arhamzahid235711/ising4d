import Ising4D.formal.Visit

/-!
# The tested one-visit switch

This is the finite, single-site part of the uncapped insertion in eq:insfull.
The error is estimated under the switched pair. No annular probability bound
or separation of scales is assumed. Separation here means absence of a
positive-count path from the inner to the outer vertex set in one colouring.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch

variable {E V : Type*}

def Touch (G : Bonds E V) (n : Counts E) (R : V → Prop) (a : V) : Prop :=
  ∃ b, R b ∧ Joined G n a b

def Separated (G : Bonds E V) (n : Counts E) (L R : V → Prop) : Prop :=
  ∀ a, L a → ¬ Touch G n R a

theorem touch_of_mem (G : Bonds E V) (n : Counts E) {R : V → Prop} {a : V}
    (ha : R a) : Touch G n R a :=
  ⟨a,ha,Joins.refl _ _ _ _⟩

theorem touch_iff {G : Bonds E V} {n : Counts E} {a b : V}
    (R : V → Prop) (h : Joined G n a b) :
    Touch G n R a ↔ Touch G n R b := by
  constructor
  · rintro ⟨x,hx,p⟩
    exact ⟨x,hx,h.symm.trans p⟩
  · rintro ⟨x,hx,p⟩
    exact ⟨x,hx,h.trans p⟩

theorem touch_closed (G : Bonds E V) (n : Counts E) (R : V → Prop) :
    ClosedFor G n (fun _ => False) (Touch G n R) :=
  fun e he hi => touch_iff R (Joins.edge G n _ e he hi)

theorem ClosedFor.mono {G : Bonds E V} {N n : Counts E} {I : E → Prop} {S : V → Prop}
    (h : ClosedFor G N I S) (hn : n ≤ N) : ClosedFor G n I S :=
  fun e he hi => h e (he.trans_le (hn e)) hi

def eventTest (H : Counts E → Counts E → Prop) (n m : Counts E) : ℝ := by
  classical
  exact if H n m then 1 else 0

theorem eventTest_bound (H : Counts E → Counts E → Prop) (n m : Counts E) :
    |eventTest H n m| ≤ 1 := by
  unfold eventTest
  split <;> simp

variable [DecidableEq V]

theorem cut_misses_pair (S : V → Prop) {a b : V} (ha : ¬ S a) (hb : ¬ S b) :
    cut S (pair a b) = 0 := by
  funext v
  by_cases hv : S v
  · have h1 : v ≠ a := fun h => ha (h ▸ hv)
    have h2 : v ≠ b := fun h => hb (h ▸ hv)
    simp [cut, hv, pair, site, h1, h2]
  · simp [cut, hv]

theorem cut_covers_pair (S : V → Prop) {a b : V} (ha : S a) (hb : S b) :
    cut S (pair a b) = pair a b := by
  funext v
  by_cases hv : S v
  · simp [cut, hv]
  · have h1 : v ≠ a := fun h => hv (h.symm ▸ ha)
    have h2 : v ≠ b := fun h => hv (h.symm ▸ hb)
    simp [cut, hv, pair, site, h1, h2]

variable [Fintype E]

theorem closed_unroll (G : Bonds E V) {N : Counts E} (c : Bits (Copies N))
    (S : V → Prop) (h : ClosedFor G (tally c) (fun _ => False) S) :
    ClosedOn (G.unroll N) c S := by
  intro v u hu hcu
  rcases (G.mem_unroll_inc N v u).mp hu with rfl|rfl
  · exact Iff.rfl
  · exact h u.1 (tally_pos c u hcu) (by simp)

/-- A witnessing count split suffices for existence. The weighted identity
uses a single toggle over the entire uncoloured fibre. -/
theorem movable_from_components (G : Bonds E V) (I O : E → Prop) (D : Bits V)
    (n m : Counts E) (S T : V → Prop)
    (hs : ClosedFor G n (fun _ => False) S) (ht : ClosedFor G m (fun _ => False) T)
    (hi : ∀ e, I e → ¬ S (G.left e) ∧ ¬ T (G.left e))
    (ho : ∀ e, O e → S (G.left e) ∧ T (G.left e))
    (hd : cut S (G.boundary n) + cut T (G.boundary m) = D) :
    Movable G I O D (n + m) := by
  classical
  obtain ⟨c, hc⟩ := exists_tally (show n ≤ n+m from le_self_add)
  have hc' : tally (second c) = m := by
    rw [tally_second, hc]
    exact funext fun e => Nat.add_sub_cancel_left (n e) (m e)
  refine from_components (G.unroll (n+m)) _ _ c S T D
    (closed_unroll G c S (by rwa [hc])) (closed_unroll G (second c) T (by rwa [hc']))
    (fun u hu => hi u.1 hu) (fun u hu => ho u.1 hu) ?_
  rwa [Bonds.unroll_boundary, Bonds.unroll_boundary, hc, hc']

variable [Fintype V]

/-- The short component hits the exterior, or some component of either
single current crosses, or the far terminal is not exterior. If a long
source component hits the inner set and x is exterior, it already crosses. -/
def InsertionBad (G : Bonds E V) (L R : V → Prop) (a x : V)
    (n m : Counts E) : Prop :=
  ¬R x ∨ Touch G n R a ∨ ¬Separated G n L R ∨ ¬Separated G m L R

theorem movable_insertion (G : Bonds E V) (I O : E → Prop) (L R : V → Prop)
    (a x u : V) (n m : Counts E)
    (hi : ∀ e, I e → L (G.left e)) (ho : ∀ e, O e → R (G.left e))
    (hn : G.boundary n = pair a u) (hm : G.boundary m = pair u x)
    (good : ¬ InsertionBad G L R a x n m) :
    Movable G I O (pair u x) (n+m) := by
  classical
  simp only [InsertionBad, not_or, not_not] at good
  obtain ⟨hx, ha, h1, h2⟩ := good
  refine movable_from_components G I O _ n m (Touch G n R) (Touch G m R)
    (touch_closed _ _ _) (touch_closed _ _ _)
    (fun e he => ⟨h1 _ (hi e he), h2 _ (hi e he)⟩)
    (fun e he => ⟨touch_of_mem _ _ (ho e he), touch_of_mem _ _ (ho e he)⟩) ?_
  have hu := (touch_iff R (source_joined G n a u hn)).not.mp ha
  have hx' := touch_of_mem G m hx
  have hu' := (touch_iff R (source_joined G m u x hm)).mpr hx'
  rw [hn, hm, cut_misses_pair _ ha hu, cut_covers_pair _ hu' hx', zero_add]

theorem visit_reorient (G : Bonds E V) (J : E → ℝ) (a x u : V)
    (F : Counts E → Counts E → ℝ) :
    pairW G J J (pair a x) 0 (onTotal (fun N => Joined G N a u) F) =
      pairW G J J (pair a x) 0 (onTotal (fun N => Joined G N u x) F) := by
  refine pairW_congr_sources G J J _ _ fun n m hn _ => ?_
  have ha := (source_joined G n a x hn).mono (show n ≤ n+m from le_self_add)
  have he : Joined G (n+m) a u ↔ Joined G (n+m) u x :=
    ⟨fun hu => hu.symm.trans ha, fun hu => ha.trans hu.symm⟩
  classical
  exact if_congr he rfl rfl

theorem visit_automatic (G : Bonds E V) (J : E → ℝ) (a x u : V)
    (F : Counts E → Counts E → ℝ) :
    pairW G J J (pair a u) (pair u x) (onTotal (fun N => Joined G N u x) F) =
      pairW G J J (pair a u) (pair u x) F := by
  refine pairW_congr_sources G J J _ _ fun n m _ hm => ?_
  exact if_pos ((source_joined G m u x hm).mono (show m ≤ n+m from le_add_self))

/-- Finite tested one-visit insertion. Joint tests need not factor.
All constants and weights are explicit. All vertices may repeat. -/
theorem tested_insertion (G : Bonds E V) (J : E → ℝ) (I O : E → Prop)
    (L R : V → Prop) (a x u : V) (F : Counts E → Counts E → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hi : ∀ e, I e → L (G.left e))
    (ho : ∀ e, O e → R (G.left e))
    (hF : Joint I O F) {M : ℝ} (hBound : ∀ N n m, |F N n m| ≤ M) :
    |pairW G J J (pair a x) 0
        (onTotal (fun N => Joined G N a u) (fun n m => F (n+m) n n)) -
      pairW G J J (pair a u) (pair u x) (fun n m => F (n+m) n m)| ≤
      2 * M * pairW G J J (pair a u) (pair u x) (eventTest (InsertionBad G L R a x)) := by
  have h := weighted_switch_error G J I O (pair a x) 0 (pair u x)
    (fun N => Joined G N u x) F hJ hF hBound
    (fun N h => movable_of_joins G N _ u x h)
  have hp : pair a x + pair u x = pair a u := by rw [pair_comm u x, pair_chain]
  rw [hp, zero_add, ← visit_reorient, visit_automatic] at h
  have hM : 0 ≤ M := (abs_nonneg _).trans (hBound 0 0 0)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two hM)
  apply pairW_mono G J J _ _ hJ hJ (onTotal_one_bound _) (eventTest_bound _)
  intro n m hn hm
  by_cases hb : InsertionBad G L R a x n m
  · rw [eventTest, if_pos hb]
    exact (le_abs_self _).trans (onTotal_one_bound _ n m)
  · have hm' := movable_insertion G I O L R a x u n m hi ho hn hm hb
    simp [eventTest, hb, onTotal, hm']

end
end IsingCurrent
