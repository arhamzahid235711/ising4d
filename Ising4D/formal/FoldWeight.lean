import Ising4D.formal.Folding

/-!
# Folding one current into a pair with the exact factorial weight

Start with an extra current of coupling zero. For each bond on the
negative side, exchange its count with the dummy count on the
reflected bond. This simultaneous permutation is an involution.
The new colours have common coupling on the strictly positive
side. Plane bonds stay only in the first colour.
-/

namespace IsingCurrent.Folding

open CurrentSwitch Finset
open scoped Classical
noncomputable section

variable {E V : Type*} {G : Bonds E V} {R : Mirror V} (D : Folding G R)

def front (_D : Folding G R) (e : E) : Prop :=
  0 < R.height (G.left e) ∨ 0 < R.height (G.right e)

def back (e : E) : Prop := D.front (D.bond e)

def first (J : E → ℝ) (e : E) : ℝ := if D.back e then 0 else J e

def second (J : E → ℝ) (e : E) : ℝ := if D.front e then J e else 0

def clear (N : Counts E) : Prop := ∀ e, D.back e → N e = 0

theorem front_nonneg (e : E) (h : D.front e) :
    0 ≤ R.height (G.left e) ∧ 0 ≤ R.height (G.right e) := by
  have hs := D.separated e
  unfold Mirror.Separated at hs
  unfold front at h
  omega

theorem back_iff (e : E) :
    D.back e ↔ R.height (G.left e) < 0 ∨ R.height (G.right e) < 0 := by
  rw [back,front]
  rcases D.ends e with ⟨a,b⟩|⟨a,b⟩ <;> rw [← a,← b,R.neg,R.neg] <;> omega

theorem not_back (e : E) (h : D.front e) : ¬D.back e := by
  rw [back_iff]
  have ht := D.front_nonneg e h
  omega

theorem same_front (J : E → ℝ) (e : E) (h : D.front e) :
    D.first J e = D.second J e := by rw [first,second,if_neg (D.not_back e h),if_pos h]

def swap (p : Counts E × Counts E) : Counts E × Counts E :=
  (fun e => if D.back e then p.2 (D.bond e) else p.1 e,
   fun e => if D.front e then p.1 (D.bond e) else p.2 e)

theorem swap_twice : Function.Involutive D.swap := by
  intro p
  ext e
  · by_cases h : D.front (D.bond e) <;> simp [swap,back,h]
  · by_cases h : D.front e <;> simp [swap,back,h]

def perm := Function.Involutive.toPerm D.swap D.swap_twice

def foldPair (n : Counts E) := D.swap (n,0)

theorem fold_clear (n : Counts E) : D.clear ((D.foldPair n).1 + (D.foldPair n).2) := by
  intro e hb
  have hn : ¬D.front e := fun h => D.not_back e h hb
  simp [foldPair,swap,hb,hn]

theorem recover (n : Counts E) : (D.foldPair n).1 + (D.foldPair n).2 ∘ D.bond = n := by
  funext e
  by_cases h : D.front (D.bond e) <;> simp [foldPair,swap,back,h]

theorem fold_total (n : Counts E) :
    D.doubled ((D.foldPair n).1 + (D.foldPair n).2) = D.doubled n := by
  have he (m q : Counts E) : D.doubled (m+q) = D.doubled (m + q ∘ D.bond) := by
    funext e
    simp only [doubled,Pi.add_apply,Function.comp_apply,twice_apply]
    ac_rfl
  rw [he,recover]

variable [Fintype E]

theorem weight_swap (J : E → ℝ) (hb : D.balanced J) (p : Counts E × Counts E) :
    weight (D.first J) (D.swap p).1 * weight (D.second J) (D.swap p).2 =
      weight J p.1 * weight 0 p.2 := by
  let r := D.twice.toPerm D.bond
  have hw (L : E → ℝ) (m : Counts E) :
      weight L m = ∏ e, L (D.bond e) ^ m (D.bond e) / ((m (D.bond e)).factorial : ℝ) :=
    (Equiv.prod_comp r (fun e => L e ^ m e / ((m e).factorial : ℝ))).symm
  rw [hw (D.second J),hw 0,weight,weight,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases h : D.front (D.bond e)
  · simp only [first,second,back,swap,if_pos h,twice_apply,hb e,Pi.zero_apply]
    rw [mul_comm]
  · simp [first,second,back,swap,h]

variable [DecidableEq V]

def flipMask (_D : Folding G R) (A : Bits V) : Bits V := A ∘ R.reflect

omit [Fintype E] [DecidableEq V] in
theorem flipMask_add (A B : Bits V) : D.flipMask (A+B) = D.flipMask A + D.flipMask B := rfl

omit [Fintype E] in
theorem flipMask_pair (x y : V) :
    D.flipMask (pair x y) = pair (R.reflect x) (R.reflect y) := by
  have he (x z : V) : R.reflect z = x ↔ z = R.reflect x :=
    ⟨fun h => by rw [← h,R.twice_apply],fun h => by rw [h,R.twice_apply]⟩
  funext z
  simp [flipMask,pair,site,he]

theorem mirror_boundary (n : Counts E) :
    G.boundary (n ∘ D.bond) = D.flipMask (G.boundary n) := by
  funext v
  change (∑ e ∈ G.inc v, (n (D.bond e) : Fin 2)) =
    ∑ e ∈ G.inc (R.reflect v), (n e : Fin 2)
  simp only [Bonds.inc,sum_filter]
  refine Fintype.sum_equiv (Function.Involutive.toPerm D.bond D.twice) _ _ fun e => ?_
  have hn (x : V) : R.reflect v = R.reflect x ↔ v = x := R.twice.injective.eq_iff
  have he : (v = G.left e ∨ v = G.right e) ↔
      (R.reflect v = G.left (D.bond e) ∨ R.reflect v = G.right (D.bond e)) := by
    rcases D.ends e with ⟨a,b⟩|⟨a,b⟩ <;> rw [← a,← b,hn,hn]
    tauto
  exact if_congr he rfl rfl

theorem fold_boundary (n : Counts E) :
    G.boundary (D.foldPair n).1 + D.flipMask (G.boundary (D.foldPair n).2) = G.boundary n := by
  rw [← mirror_boundary,← Bonds.boundary_add,recover]

end
end IsingCurrent.Folding
