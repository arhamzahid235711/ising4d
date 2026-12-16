import Ising4D.formal.OddBond
import Ising4D.formal.Remote

/-!
# Removing all units at a specified bond

The two different pivotal events use different selections of counts.
An occupied support bridge has an arbitrary odd first count and any
even second count. A bridge of the labelled multigraph has first count
one and second count zero. The factorial weights of these two count
selections are recovered exactly by the same permutation argument.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch
open scoped Classical

variable {E V : Type*}

/-- The first count on e is selected by R. -/
def selectCount (e : E) (R : ℕ → Prop) (F : Counts E → Counts E → ℝ)
    (n m : Counts E) : ℝ := if R (n e) then F n m else 0

theorem selectCount_bound (e : E) (R : ℕ → Prop) {F : Counts E → Counts E → ℝ} {M : ℝ}
    (hf : ∀ n m, |F n m| ≤ M) (n m : Counts E) : |selectCount e R F n m| ≤ M := by
  unfold selectCount
  split
  · exact hf n m
  · exact abs_zero.trans_le ((abs_nonneg _).trans (hf n m))

/-- A factorial sum restricted to one selection of counts. -/
def edgeSelect (R : ℕ → Prop) (j : ℝ) (k : ℕ) : ℝ :=
  if R k then j^k / (k.factorial : ℝ) else 0

def noCopies (k : ℕ) : Prop := k = 0
def oneCopy (k : ℕ) : Prop := k = 1
def oddCopies (k : ℕ) : Prop := (k : Fin 2) ≠ 0
def evenCopies (k : ℕ) : Prop := (k : Fin 2) = 0

theorem noCopies_sum (j : ℝ) : HasSum (edgeSelect noCopies j) 1 := by
  refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun k => ?_
  by_cases hk : k = 0 <;> simp [edgeSelect,noCopies,hk]

theorem oneCopy_sum (j : ℝ) : HasSum (edgeSelect oneCopy j) j := by
  refine (hasSum_ite_eq (1 : ℕ) j).congr_fun fun k => ?_
  by_cases hk : k = 1 <;> simp [edgeSelect,oneCopy,hk]

theorem oddCopies_sum (j : ℝ) : HasSum (edgeSelect oddCopies j) (Real.sinh j) := by
  refine (edge_odd_sum j).congr_fun fun k => ?_
  unfold edgeSelect oddCopies edgeOdd
  split <;> simp_all

theorem evenCopies_sum (j : ℝ) : HasSum (edgeSelect evenCopies j) (Real.cosh j) := by
  refine (edge_even_sum j).congr_fun fun k => ?_
  unfold edgeSelect evenCopies edgeEven
  split <;> simp_all

variable [Fintype E] [DecidableEq V]

theorem erase_parity (G : Bonds E V) (n : Counts E) (e : E) :
    G.boundary n = G.boundary (Function.update n e 0) +
      if (n e : Fin 2) = 0 then 0 else pair (G.left e) (G.right e) := by
  have he : n = Function.update n e 0 + (fun f => if f = e then n e else 0) := by
    funext f
    by_cases h : f = e
    · subst f
      simp
    · simp [h]
  calc
    _ = G.boundary (Function.update n e 0 + (fun f => if f = e then n e else 0)) :=
      congrArg G.boundary he
    _ = _ := by rw [Bonds.boundary_add,boundary_single]

theorem erase_mass (G : Bonds E V) (J : E → ℝ) (A D : Bits V)
    (n : Counts E) (e : E)
    (hD : (if (n e : Fin 2) = 0 then 0 else pair (G.left e) (G.right e)) = D) :
    mass G J A n = mass G J (A + D) (Function.update n e 0) *
      (J e ^ n e / ((n e).factorial : ℝ)) := by
  have he : G.boundary n = A ↔ G.boundary (Function.update n e 0) = A + D := by
    rw [erase_parity G n e,hD]
    constructor
    · exact fun h => by rw [← h, CurrentSwitch.add_cancel]
    · exact fun h => by rw [h,CurrentSwitch.add_cancel]
  by_cases h : G.boundary n = A
  · simp only [mass,if_pos h,if_pos (he.mp h)]
    simpa using weight_update J n e 0
  · simp only [mass,if_neg h,if_neg (mt he.mpr h),zero_mul]

theorem select_exchange (G : Bonds E V) (J K : E → ℝ)
    (A B D : Bits V) (e : E) (R : ℕ → Prop) (F : Counts E → Counts E → ℝ)
    (hr : ∀ k, R k → (if (k : Fin 2) = 0 then 0 else pair (G.left e) (G.right e)) = D)
    (hf : IgnoresBond e F) (n m : Counts E) (k : ℕ) :
    pairTerm G J K A B (selectCount e R F) (n,m) * edgeSelect noCopies (J e) k =
      pairTerm G J K (A+D) B (selectCount e noCopies F) (Function.update n e k,m) *
        edgeSelect R (J e) (n e) := by
  by_cases h : R (n e)
  swap
  · simp [pairTerm,selectCount,edgeSelect,h]
  by_cases hk : k = 0
  swap
  · simp [pairTerm,selectCount,edgeSelect,noCopies,hk]
  subst k
  have ht := hf n (Function.update n e 0) m fun f hu => by simp [hu]
  simp only [pairTerm,selectCount,edgeSelect,noCopies,Function.update_self,if_pos h,if_true,ht]
  rw [erase_mass G J A D n e (hr _ h)]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
  ac_rfl

/-- No division by either a coupling or a spin correlation. -/
theorem remove_selected (G : Bonds E V) (J K : E → ℝ)
    (A B D : Bits V) (e : E) (R : ℕ → Prop) (F : Counts E → Counts E → ℝ)
    (hr : ∀ k, R k → (if (k : Fin 2) = 0 then 0 else pair (G.left e) (G.right e)) = D)
    (hf : IgnoresBond e F) {c M : ℝ} (hs : HasSum (edgeSelect R (J e)) c)
    (hb : ∀ n m, |F n m| ≤ M) :
    pairW G J K A B (selectCount e R F) =
      c * pairW G J K (A+D) B (selectCount e noCopies F) := by
  have hu := hasSum_real_mul
    (summable_pairTerm G J A K B _ (selectCount_bound e R hb)).hasSum (noCopies_sum (J e))
  have ht := hasSum_real_mul
    (summable_pairTerm G J (A+D) K B _ (selectCount_bound e noCopies hb)).hasSum hs
  rw [mul_one] at hu
  rw [pairW,pairW,← mul_div_assoc,mul_comm c]
  congr 1
  refine hu.tsum_eq.symm.trans (Eq.trans ?_ ht.tsum_eq)
  rw [← (countExchange e).tsum_eq (fun p =>
    pairTerm G J K (A+D) B (selectCount e noCopies F) p.1 * edgeSelect R (J e) p.2)]
  exact tsum_congr fun p => select_exchange G J K A B D e R F hr hf p.1.1 p.1.2 p.2

end
end IsingCurrent
