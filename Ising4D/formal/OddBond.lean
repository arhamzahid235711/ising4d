import Ising4D.formal.Visit
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# Changing parity at one marked bond

The test can read both currents but must ignore the marked count in the
first. The source pair changes by the endpoints of that bond. The factor
is exactly tanh of its coupling, including a coupling of zero.

We sum over one auxiliary edge count and swap this count with the marked
one. This is a permutation of the unbounded discrete summation domain.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset

def edgeEven (j : ℝ) (k : ℕ) : ℝ :=
  if (k : Fin 2) = 0 then j ^ k / (k.factorial : ℝ) else 0

def edgeOdd (j : ℝ) (k : ℕ) : ℝ :=
  if (k : Fin 2) ≠ 0 then j ^ k / (k.factorial : ℝ) else 0

theorem edge_even_sum (j : ℝ) : HasSum (edgeEven j) (Real.cosh j) := by
  rw [Real.cosh_eq]
  refine (((hasSum_single_edge j).add (hasSum_single_edge (-j))).div_const 2).congr_fun ?_
  intro k
  unfold edgeEven
  by_cases h : (k : Fin 2) = 0
  · have he : Even k := even_iff_two_dvd.mpr (Fin.natCast_eq_zero.mp h)
    rw [if_pos h, he.neg_pow]
    ring
  · have ho : Odd k := Nat.not_even_iff_odd.mp fun he =>
      h (Fin.natCast_eq_zero.mpr (even_iff_two_dvd.mp he))
    rw [if_neg h, ho.neg_pow]
    ring

theorem edge_odd_sum (j : ℝ) : HasSum (edgeOdd j) (Real.sinh j) := by
  rw [Real.sinh_eq]
  refine (((hasSum_single_edge j).sub (hasSum_single_edge (-j))).div_const 2).congr_fun ?_
  intro k
  unfold edgeOdd
  by_cases h : (k : Fin 2) = 0
  · have he : Even k := even_iff_two_dvd.mpr (Fin.natCast_eq_zero.mp h)
    rw [if_neg (not_not.mpr h), he.neg_pow]
    ring
  · have ho : Odd k := Nat.not_even_iff_odd.mp fun he =>
      h (Fin.natCast_eq_zero.mpr (even_iff_two_dvd.mp he))
    rw [if_pos h, ho.neg_pow]
    ring

theorem bond_tanh_nonneg (j : ℝ) (h : 0 ≤ j) : 0 ≤ Real.tanh j := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
    ((neg_nonpos.mpr h).trans h))) zero_le_two) (Real.cosh_pos _).le

variable {E V : Type*}

def countOdd (e : E) (F : Counts E → Counts E → ℝ) (n m : Counts E) : ℝ :=
  if (n e : Fin 2) ≠ 0 then F n m else 0

def countEven (e : E) (F : Counts E → Counts E → ℝ) (n m : Counts E) : ℝ :=
  if (n e : Fin 2) = 0 then F n m else 0

theorem countOdd_bound (e : E) {F : Counts E → Counts E → ℝ} {M : ℝ}
    (hF : ∀ n m, |F n m| ≤ M) (n m : Counts E) : |countOdd e F n m| ≤ M := by
  unfold countOdd
  split
  · exact hF n m
  · exact abs_zero.trans_le ((abs_nonneg _).trans (hF n m))

theorem countEven_bound (e : E) {F : Counts E → Counts E → ℝ} {M : ℝ}
    (hF : ∀ n m, |F n m| ≤ M) (n m : Counts E) : |countEven e F n m| ≤ M := by
  unfold countEven
  split
  · exact hF n m
  · exact abs_zero.trans_le ((abs_nonneg _).trans (hF n m))

/-- The marked first count is the only erased datum. -/
def IgnoresBond (e : E) (F : Counts E → Counts E → ℝ) : Prop :=
  ∀ n n' m, (∀ f, f ≠ e → n f = n' f) → F n m = F n' m

section Update

variable [DecidableEq E]

def countExchange (e : E) :
    ((Counts E × Counts E) × ℕ) ≃ ((Counts E × Counts E) × ℕ) :=
  let T := fun p : (Counts E × Counts E) × ℕ =>
    ((Function.update p.1.1 e p.2, p.1.2), p.1.1 e)
  have h : Function.Involutive T := by
    rintro ⟨⟨n,m⟩,k⟩
    simp [T]
  ⟨T,T,h,h⟩

variable [Fintype E] [DecidableEq V]

theorem weight_update (J : E → ℝ) (n : Counts E) (e : E) (k : ℕ) :
    weight J n * (J e ^ k / (k.factorial : ℝ)) =
    weight J (Function.update n e k) * (J e ^ n e / ((n e).factorial : ℝ)) := by
  let w := fun (m : Counts E) (f : E) => J f ^ m f / ((m f).factorial : ℝ)
  have h : (∏ f ∈ univ.erase e, w n f) =
      ∏ f ∈ univ.erase e, w (Function.update n e k) f := by
    exact prod_congr rfl fun f hf => by simp [w, (mem_erase.mp hf).1]
  unfold weight
  rw [← prod_erase_mul _ (w n) (mem_univ e),
    ← prod_erase_mul _ (w (Function.update n e k)) (mem_univ e), h]
  simp only [w, Function.update_self]
  ac_rfl

theorem boundary_single (G : Bonds E V) (e : E) (k : ℕ) :
    G.boundary (fun f => if f = e then k else 0) =
      if (k : Fin 2) = 0 then 0 else pair (G.left e) (G.right e) := by
  funext v
  have hz : ∀ t : Fin 2, t ≠ 0 → t = 1 := by decide
  simp only [Bonds.boundary, apply_ite (Nat.cast : ℕ → Fin 2), Nat.cast_zero,
    sum_ite_eq', Bonds.mem_inc]
  by_cases hk : (k : Fin 2) = 0
  · simp [hk]
  · rw [if_neg hk, hz _ hk]
    exact endpoint_bit G e v 1

theorem boundary_update (G : Bonds E V) (n : Counts E) (e : E) (k : ℕ)
    (hn : (n e : Fin 2) ≠ 0) (hk : (k : Fin 2) = 0) :
    G.boundary n = G.boundary (Function.update n e k) + pair (G.left e) (G.right e) := by
  let r := Function.update n e 0
  have h1 : n = r + (fun f => if f = e then n e else 0) := by
    funext f
    by_cases h : f = e
    · subst f
      simp [r]
    · simp [r,h]
  have h2 : Function.update n e k = r + (fun f => if f = e then k else 0) := by
    funext f
    by_cases h : f = e
    · subst f
      simp [r]
    · simp [r,h]
  rw [h2, h1, Bonds.boundary_add, Bonds.boundary_add, boundary_single, boundary_single,
    if_neg hn, if_pos hk, add_zero]

theorem mass_update (G : Bonds E V) (J : E → ℝ) (A : Bits V)
    (n : Counts E) (e : E) (k : ℕ) (hn : (n e : Fin 2) ≠ 0) (hk : (k : Fin 2) = 0) :
    mass G J A n * (J e ^ k / (k.factorial : ℝ)) =
    mass G J (A + pair (G.left e) (G.right e)) (Function.update n e k) *
      (J e ^ n e / ((n e).factorial : ℝ)) := by
  have h : G.boundary n = A ↔
      G.boundary (Function.update n e k) = A + pair (G.left e) (G.right e) := by
    rw [boundary_update G n e k hn hk]
    constructor
    · exact fun he => by rw [← he, CurrentSwitch.add_cancel]
    · exact fun he => by rw [he, CurrentSwitch.add_cancel]
  by_cases he : G.boundary n = A
  · simp only [mass, if_pos he, if_pos (h.mp he)]
    exact weight_update _ _ _ _
  · simp only [mass, if_neg he, if_neg (mt h.mpr he), zero_mul]

/-- Swap the first count on e with the auxiliary count k. -/
theorem odd_even_exchange (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (e : E) (F : Counts E → Counts E → ℝ) (hF : IgnoresBond e F)
    (n m : Counts E) (k : ℕ) :
    pairTerm G J K A B (countOdd e F) (n,m) * edgeEven (J e) k =
      pairTerm G J K (A + pair (G.left e) (G.right e)) B (countEven e F)
        (Function.update n e k,m) * edgeOdd (J e) (n e) := by
  by_cases hn : (n e : Fin 2) = 0
  · simp [pairTerm, countOdd, edgeOdd, hn]
  by_cases hk : (k : Fin 2) = 0
  swap
  · simp [pairTerm, countEven, edgeEven, hk]
  have ht := hF n (Function.update n e k) m fun f hf => by simp [hf]
  simp only [pairTerm, countOdd, countEven, Function.update_self, edgeEven,
    edgeOdd, if_pos hn, if_pos hk, ht]
  calc
    _ = mass G J A n * (J e ^ k / (k.factorial : ℝ)) *
        (mass G K B m * F (Function.update n e k) m) := by ac_rfl
    _ = _ := by
      rw [mass_update G J A n e k hn hk]
      ac_rfl

end Update

variable [Fintype E] [DecidableEq V]

theorem odd_even_raw (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (e : E) (F : Counts E → Counts E → ℝ) (hF : IgnoresBond e F)
    {M : ℝ} (hB : ∀ n m, |F n m| ≤ M) :
    pairRaw G J K A B (countOdd e F) * Real.cosh (J e) =
      pairRaw G J K (A + pair (G.left e) (G.right e)) B (countEven e F) *
      Real.sinh (J e) := by
  classical
  let A' := A + pair (G.left e) (G.right e)
  have hs := hasSum_real_mul
    (summable_pairTerm G J A K B (countOdd e F) (countOdd_bound e hB)).hasSum
    (edge_even_sum (J e))
  have ht := hasSum_real_mul
    (summable_pairTerm G J A' K B (countEven e F) (countEven_bound e hB)).hasSum
    (edge_odd_sum (J e))
  refine hs.tsum_eq.symm.trans (Eq.trans ?_ ht.tsum_eq)
  rw [← (countExchange e).tsum_eq (fun p =>
    pairTerm G J K A' B (countEven e F) p.1 * edgeOdd (J e) p.2)]
  exact tsum_congr fun p => odd_even_exchange G J K A B e F hF p.1.1 p.1.2 p.2

/-- The marked bond identity holds for arbitrary bounded tests of both
currents which ignore this single first count. -/
theorem odd_to_even (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (e : E) (F : Counts E → Counts E → ℝ) (hF : IgnoresBond e F)
    {M : ℝ} (hB : ∀ n m, |F n m| ≤ M) :
    pairW G J K A B (countOdd e F) =
      Real.tanh (J e) * pairW G J K (A + pair (G.left e) (G.right e)) B (countEven e F) := by
  rw [pairW, pairW, ← mul_div_assoc]
  congr 1
  rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div]
  apply (eq_div_iff (Real.cosh_pos _).ne').mpr
  rw [odd_even_raw G J K A B e F hF hB, mul_comm]

end
end IsingCurrent
