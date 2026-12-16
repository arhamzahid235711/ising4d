import Ising4D.formal.PalmIteration
import Ising4D.formal.PalmWeights

/-!
# Inverse moments from small-count probabilities

The proof applies to any countable probability mass and any observable
at least one on its support. Only a finite sum of dyadic majorants is
needed. The final estimates concern the actual lattice Palm count.
-/

namespace IsingLattice.PalmEstimate

open IsingCurrent Finset
open scoped Classical
noncomputable section

variable {β a p σ C u x : ℝ}

def momentBudget (C p σ : ℝ) : ℝ :=
  1 + C*(2:ℝ)^p * (1 - (2:ℝ)^p / (2:ℝ)^σ)⁻¹

private def amount (p : ℝ) (i : ℕ) : ℝ := (2:ℝ)^p * ((2:ℝ)^p)^i

private theorem amount_nonneg (p : ℝ) (i : ℕ) : 0 ≤ amount p i := by
  unfold amount
  positivity

private theorem power_switch (p : ℝ) (i : ℕ) :
    ((2:ℝ)^i)^p = ((2:ℝ)^p)^i := by
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (i:ℝ),Real.rpow_mul_natCast (by norm_num)]

private theorem dyadic_point {N : ℕ} (ha : 0 < a) (hx : 1 ≤ x) (hp : 0 ≤ p)
    (hN : a < (2:ℝ)^N) :
    (a/x)^p ≤ 1 + ∑ i ∈ range N, amount p i * below (a/(2:ℝ)^i) x := by
  let f (i : ℕ) := amount p i * below (a/(2:ℝ)^i) x
  have hf (i) (_ : i ∈ range N) : 0 ≤ f i :=
    mul_nonneg (amount_nonneg _ _) (below_bounds _ _).1
  have hx' := zero_lt_one.trans_le hx
  by_cases hr : 1 ≤ a/x
  · obtain ⟨i,hi,hj⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ)<2)
    have hg : i < N := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      ((hi.trans (div_le_self ha.le hx)).trans_lt hN)
    have hu : x ≤ a/(2:ℝ)^i := by
      rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^i),mul_comm]
      exact (le_div_iff₀ hx').mp hi
    have ht : (a/x)^p ≤ f i := by
      have h := Real.rpow_le_rpow (div_nonneg ha.le hx'.le) hj.le hp
      rw [power_switch,pow_succ'] at h
      simpa only [f,amount,below,if_pos hu,mul_one] using h
    exact ht.trans ((single_le_sum hf (mem_range.mpr hg)).trans (le_add_of_nonneg_left zero_le_one))
  · exact (Real.rpow_le_one (div_nonneg ha.le hx'.le) (lt_of_not_ge hr).le hp).trans
      (le_add_of_nonneg_right (sum_nonneg hf))

variable {α γ : Type*} (P : PalmWeights α) (X : α → ℝ)

/-- This condition is only imposed on positive-mass states. -/
def CountSupport (P : PalmWeights α) (X : α → ℝ) : Prop :=
  ∀ i, P.w i ≠ 0 → 1 ≤ X i

def Tail (P : PalmWeights α) (X : α → ℝ) (a σ C : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → P.avg (fun i => below u (X i)) ≤ C*(u/a)^σ

theorem reciprocal_summable (hX : CountSupport P X) (ha : 0 < a) (hp : 0 ≤ p) :
    Summable (fun i => P.w i * (a/X i)^p) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (P.total.summable.mul_right (a^p))
  · intro i
    by_cases hi : P.w i = 0
    · rw [hi,zero_mul]
    · have hx := zero_lt_one.trans_le (hX i hi)
      exact mul_nonneg (P.nonneg i) (Real.rpow_nonneg (div_nonneg ha.le hx.le) _)
  · intro i
    by_cases hi : P.w i = 0
    · simp [hi]
    · have hx := zero_lt_one.trans_le (hX i hi)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg ha.le hx.le)
        (div_le_self ha.le (hX i hi)) hp) (P.nonneg i)

private theorem dyadic_avg (hX : CountSupport P X) (ha : 0 < a) (hp : 0 ≤ p)
    {N : ℕ} (hN : a < (2:ℝ)^N) :
    P.avg (fun i => (a/X i)^p) ≤ 1 + ∑ j ∈ range N,
      amount p j * P.avg (fun i => below (a/(2:ℝ)^j) (X i)) := by
  let F (j : ℕ) (i : α) := below (a/(2:ℝ)^j) (X i)
  have hs (j : ℕ) (_ : j ∈ range N) :
      HasSum (fun i => amount p j * (P.w i * F j i)) (amount p j * P.avg (F j)) := by
    have ht : Summable (fun i => P.w i * F j i) :=
      P.integrable fun i => (abs_of_nonneg (below_bounds _ _).1).trans_le (below_bounds _ _).2
    exact ht.hasSum.mul_left _
  have ht := P.total.add (hasSum_sum hs)
  refine hasSum_le ?_ (reciprocal_summable P X hX ha hp).hasSum ht
  intro i
  by_cases hi : P.w i = 0
  · simp [hi]
  · have h := mul_le_mul_of_nonneg_left (dyadic_point ha (hX i hi) hp hN) (P.nonneg i)
    rw [mul_add,mul_one,mul_sum] at h
    simpa only [F,mul_left_comm (P.w i)] using h

private theorem dyadic_cost (hT : Tail P X a σ C) (ha : 0 < a) (p : ℝ) (j : ℕ) :
    amount p j * P.avg (fun i => below (a/(2:ℝ)^j) (X i)) ≤
      C*(2:ℝ)^p * ((2:ℝ)^p / (2:ℝ)^σ)^j := by
  refine le_trans (mul_le_mul_of_nonneg_left (hT _ (by positivity : 0 < a/(2:ℝ)^j))
    (amount_nonneg p j)) (le_of_eq ?_)
  rw [show a/(2:ℝ)^j/a = 1/(2:ℝ)^j by field_simp; ring, Real.div_rpow zero_le_one (by positivity),
    Real.one_rpow,power_switch,div_pow,amount]
  ring

theorem inverse_moment (hX : CountSupport P X) (hT : Tail P X a σ C)
    (ha : 0 < a) (hC : 0 ≤ C) (hp : 0 ≤ p) (hσ : p < σ) :
    P.avg (fun i => (a/X i)^p) ≤ momentBudget C p σ := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ) < 2)
  have hq : (2:ℝ)^p/(2:ℝ)^σ < 1 :=
    (div_lt_one (by positivity)).mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hσ)
  have hg := (hasSum_geometric_of_lt_one (by positivity) hq).mul_left (C*(2:ℝ)^p)
  refine (dyadic_avg P X hX ha hp hN).trans (add_le_add le_rfl ?_)
  refine (sum_le_sum (s := range N) fun j _ => dyadic_cost P X hT ha p j).trans ?_
  exact ((hg.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans hg.tsum_eq.le)

theorem no_small_count (hX : CountSupport P X) (hu : u < 1) :
    P.avg (fun i => below u (X i)) = 0 := by
  trans ∑' _ : α, (0:ℝ)
  swap
  · exact tsum_zero
  refine tsum_congr fun i => ?_
  by_cases hi : P.w i = 0
  · simp [hi]
  · simp [below,not_le.mpr (hu.trans_le (hX i hi))]

/-- Quantitative change of count law with additive error on the
original measure. No conditioning on a low count is used. -/
theorem transfer_tail (Q : PalmWeights γ) (Y : γ → ℝ) {δ : ℝ}
    (hY : CountSupport Q Y) (hT : Tail P X a σ C)
    (ha : 0 < a) (hC : 0 ≤ C) (hd : 0 ≤ δ) (hσ : 0 ≤ σ)
    (h : ∀ u : ℝ, 1 ≤ u → Q.avg (fun i => below u (Y i)) ≤
      P.avg (fun i => below u (X i)) + δ/a^σ) :
    Tail Q Y a σ (C+δ) := by
  intro u hu
  by_cases h1 : 1 ≤ u
  · rw [add_mul]
    refine (h u h1).trans (add_le_add (hT u hu) ?_)
    rw [Real.div_rpow hu.le ha.le,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hd (Real.one_le_rpow h1 hσ))
      (Real.rpow_nonneg ha.le _)
  · rw [no_small_count Q Y hY (lt_of_not_ge h1)]
    positivity

theorem rescale_tail {b K : ℝ} (hT : Tail P X a σ C) (ha : 0 < a) (hb : 0 < b)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hK : 0 < K) (hk : b ≤ K*a) :
    Tail P X b σ (C*K^σ) := by
  intro u hu
  rw [mul_assoc,← Real.mul_rpow hK.le (div_nonneg hu.le hb.le)]
  refine (hT u hu).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hu.le ha.le) ?_ hσ) hC)
  rw [← mul_div_assoc,div_le_div_iff₀ ha hb]
  linarith only [mul_le_mul_of_nonneg_left hk hu.le]

def observations (hβ : 0 ≤ β) (hG : Summable (G β)) : PalmWeights PalmPair :=
  ⟨commonLaw β 0,commonLaw_nonneg hβ 0,commonLaw_mass hβ hG 0⟩

theorem common_inverse (hβ : 0 ≤ β) (hG : Summable (G β)) (U : ℕ)
    (ha : 0 < a) (hC : 0 ≤ C) (hp : 0 ≤ p) (hσ : p < σ)
    (hT : ∀ u : ℝ, 0 < u → small β (box U) u ≤ C*(u/a)^σ) :
    mean β (fun P => (a / commonCount (box U) P)^p) ≤ momentBudget C p σ :=
  inverse_moment (observations hβ hG) (commonCount (box U)) (commonCount_ge_one hβ U)
    hT ha hC hp hσ

/-- Full finite-cutoff conclusion of the geometric iteration. -/
theorem inverse_levels {b c D : ℝ} {n U : ℕ} {R r : ℕ → ℕ}
    (hβ : 0 ≤ β) (hG : Summable (G β))
    (hb : 0 < b) (hD : 1 ≤ D) (hp : 0 ≤ p) (hσ : p < σ) (hσ' : σ ≤ 2)
    (hgap : 120*D^σ ≤ D^2) (hc : 0 ≤ c) (hC : 2*c ≤ C) (hD' : D^σ ≤ C) (hb' : b^σ ≤ C)
    (h : TailMesh β b c D R r n)
    (hU : R n ≤ U) (ha : 0 < a) (ht : a ≤ D * level b D n) :
    mean β (fun P => (a / commonCount (box U) P)^p) ≤ momentBudget (C*D^σ) p σ := by
  have hC' : 0 ≤ C := by linarith
  have hD0 := zero_lt_one.trans_le hD
  exact common_inverse hβ hG U ha (by positivity) hp hσ
    (fun _ hu => tail_cutoff hβ hG hb hD hu (hp.trans hσ.le) hσ' hgap hc hC hD' hb' h hU ha ht)

end
end IsingLattice.PalmEstimate
