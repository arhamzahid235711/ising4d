import Ising4D.formal.Stray

/-!
# The residual law after a stopping prefix

The algorithm choosing the prefix is immaterial to this identity.
What matters is that the event of having a prescribed exposed set
can be tested on that set, and that its consumed boundary is fixed.
All residual units of the uncoloured total are toggled. No prefix
or terminal mass appears in a denominator.
-/

namespace IsingCurrent.Trail

noncomputable section

open Finset CurrentSwitch
open scoped Classical

variable {E V : Type*}

def front (D : Finset E) (n : Counts E) : Counts E :=
  replaceOn (· ∈ D) 0 n

def back (D : Finset E) (n : Counts E) : Counts E :=
  replaceOn (· ∈ D) n 0

def reduced (D : Finset E) (J : E → ℝ) : E → ℝ :=
  eraseBonds (· ∈ D) J

theorem split_counts (D : Finset E) (n : Counts E) : front D n + back D n = n := by
  funext e
  by_cases h : e ∈ D <;> simp [front,back,replaceOn,h]

theorem back_agrees (D : Finset E) (n m : Counts E)
    (h : ∀ e, e ∉ D → n e = m e) : back D n = back D m := by
  funext e
  by_cases he : e ∈ D
  · simp [back,replaceOn,he]
  · simp [back,replaceOn,he,h e he]

theorem reduced_nonneg (D : Finset E) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) :
    ∀ e, 0 ≤ reduced D J e := eraseBonds_nonneg _ _ hJ

theorem reduced_le (D : Finset E) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) :
    ∀ e, reduced D J e ≤ J e := by
  intro e
  by_cases he : e ∈ D
  · simpa [reduced,eraseBonds,replaceOn,he] using hJ e
  · simp [reduced,eraseBonds,replaceOn,he]

variable [Fintype E] [DecidableEq V] (G : Bonds E V) (J : E → ℝ)

structure Certificate (D : Finset E) (a u : V) (P : Counts E → Prop) : Prop where
  reads : ∀ n m, (∀ e, e ∈ D → n e = m e) → (P n ↔ P m)
  boundary : ∀ n, P n → G.boundary (front D n) = pair a u

variable {D : Finset E} {a u : V} {P : Counts E → Prop}

theorem residual_source (n : Counts E) (y : V) (hn : G.boundary n = pair a y)
    (hd : G.boundary (front D n) = pair a u) :
    G.boundary (back D n) = pair u y := by
  apply add_left_cancel (a := pair a u)
  conv_lhs => lhs; rw [← hd]
  rw [← Bonds.boundary_add,split_counts,hn,pair_chain]

theorem prefix_movable (h : Certificate G D a u P) (y : V) (N : Counts E)
    (hN : G.boundary N = pair a y ∧ P N) :
    Movable G (· ∈ D) (· ∉ D) (pair u y) N := by
  apply (movable_iff_counts _ _ _ _ _).mpr
  refine ⟨back D N,le_add_self.trans_eq (split_counts D N),
    residual_source G N y hN.1 (h.boundary N hN.2),?_,?_⟩
  · intro e he
    simp [back,replaceOn,he]
  · intro e he
    simp [back,replaceOn,he]

private theorem prefix_support (h : Certificate G D a u P) (y : V) (A B : Bits V)
    (hAB : A+B = pair a y) (F : Counts E → Counts E → ℝ) :
    pairW G J (reduced D J) A B (onTotal (fun N => G.boundary N = pair a y ∧ P N) F) =
    pairW G J (reduced D J) A B (fun n m => if P n then F n m else 0) := by
  unfold pairW pairRaw
  congr 1
  refine tsum_congr fun ⟨n,m⟩ => ?_
  by_cases hn : mass G J A n = 0
  · simp [pairTerm,hn]
  by_cases hm : mass G (reduced D J) B m = 0
  · simp [pairTerm,hm]
  obtain ⟨hb,_⟩ := mass_supported _ _ _ _ hn
  obtain ⟨hc,hs⟩ := mass_supported _ _ _ _ hm
  have he (e : E) (hd : e ∈ D) : (n+m) e = n e := by
    rw [Pi.add_apply,hs e (by simp [reduced,eraseBonds,replaceOn,hd]),add_zero]
  simp only [pairTerm,onTotal,Bonds.boundary_add,hb,hc,hAB,true_and,h.reads _ _ he]

theorem observe_reduced (D : Finset E) (A : Bits V) (F : Counts E → ℝ) :
    observe G (reduced D J) A (fun n => F (back D n)) = observe G (reduced D J) A F := by
  unfold observe observedRaw
  congr 1
  refine tsum_congr fun n => ?_
  by_cases hn : mass G (reduced D J) A n = 0
  · simp [hn]
  have h : back D n = n := by
    funext e
    by_cases he : e ∈ D
    · have hz := (mass_supported _ _ _ _ hn).2 e
        (by simp [reduced,eraseBonds,replaceOn,he])
      simp [back,replaceOn,he,hz]
    · simp [back,replaceOn,he]
  simp only [h]

/-- Exact factorisation for any certified prefix and any bounded
signed test of the residual counts. A repeated source is allowed. -/
theorem prefix_switch (hJ : ∀ e, 0 ≤ J e) (h : Certificate G D a u P)
    (y : V) (F : Counts E → ℝ) {M : ℝ} (hF : ∀ n, |F n| ≤ M) :
    observe G J (pair a y) (fun n => if P n then F (back D n) else 0) =
      observe G J (pair a u) (fun n => if P n then 1 else 0) *
        observe G (reduced D J) (pair u y) F := by
  let L := reduced D J
  let U := fun e => e ∉ D
  let H := fun N => G.boundary N = pair a y ∧ P N
  have h₁ : replaceOn U J L = J := by
    funext e
    by_cases he : e ∈ D <;> simp [U,L,reduced,eraseBonds,replaceOn,he]
  have h₂ : replaceOn U L J = L := by
    funext e
    by_cases he : e ∈ D <;> simp [U,L,reduced,eraseBonds,replaceOn,he]
  have sw := weighted_switch G J L (· ∈ D) U (pair a y) 0 (pair u y) H
    (fun _ _ m => F (back D m)) (fun _ he hu => (hu he).elim)
    (fun _ _ m _ m' _ hm => congrArg F (back_agrees D m m' hm))
    (fun _ _ m => hF _) (prefix_movable G h y)
  have hp : pair a y + pair u y = pair a u := by rw [pair_comm u y,pair_chain]
  rw [h₁,h₂,hp,zero_add] at sw
  have he : pairW G J L (pair a y) 0 (onTotal H (fun n _ => F (back D n))) =
      pairW G J L (pair a u) (pair u y) (onTotal H (fun _ m => F (back D m))) := by
    rw [pairW,pairW,sw]
  rw [prefix_support G J h y _ _ (add_zero _),prefix_support G J h y _ _ (pair_chain a u y)] at he
  have hb (n m : Counts E) : |if P n then F (back D m) else 0| ≤ M := by
    split
    · exact hF _
    · exact abs_zero.trans_le ((abs_nonneg _).trans (hF m))
  rw [pairW_observe _ _ _ _ _ _ (fun n _ => hb n n),
    pairW_observe _ _ _ _ _ _ hb] at he
  simp only [observe_const,correlation_zero _ _ (reduced_nonneg D J hJ),one_mul] at he
  refine he.trans ?_
  rw [← observe_mul_const]
  apply congrArg (observe G J (pair a u))
  funext n
  by_cases hn : P n
  · simp [hn,observe_reduced]
  · simp [hn,observe_const]

end
end IsingCurrent.Trail
