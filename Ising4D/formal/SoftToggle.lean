import Ising4D.formal.Visit

/-!
# Switching with a cost per changed unit

This is the fixed-total argument of Lemma (Short paths under a change of
couplings). A witness for a low-cost toggle can be extracted from one
colouring. The actual permutation acts on all colourings of the same
labelled total. No coupling or source mass occurs in a denominator.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- Weight of an individual labelled copy of a bond. -/
def unitWeight (J K : E → ℝ) {N : Counts E} (c : Bits (Copies N)) (u : Copies N) : ℝ :=
  if c u = 1 then J u.1 else K u.1

theorem unitWeight_nonneg {J K : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    {N : Counts E} (c : Bits (Copies N)) (u : Copies N) : 0 ≤ unitWeight J K c u := by
  unfold unitWeight
  split
  · exact hJ _
  · exact hK _

/-- The two possible weights of a unit differ by factors bounded by
exp (f e). Both may vanish. -/
def ComparableBonds (J K f : E → ℝ) : Prop :=
  ∀ e, J e ≤ Real.exp (f e) * K e ∧ K e ≤ Real.exp (f e) * J e

def soften (J f : E → ℝ) (e : E) : ℝ := Real.exp (-f e) * J e

theorem soften_nonneg {J : E → ℝ} (f : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (e : E) :
    0 ≤ soften J f e :=
  mul_nonneg (Real.exp_pos _).le (hJ _)

theorem soften_comparable {J f : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (hf : ∀ e, 0 ≤ f e) :
    ComparableBonds J (soften J f) f := by
  intro e
  unfold soften
  constructor
  · rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  · exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_self (hf _))) (hJ _)

theorem unitWeight_toggle {J K f : E → ℝ} (h : ComparableBonds J K f)
    {N : Counts E} (c t : Bits (Copies N)) (u : Copies N) :
    unitWeight J K c u ≤
      Real.exp (if t u = 1 then f u.1 else 0) * unitWeight J K (c+t) u := by
  have bits : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases bits (t u) with ht|ht
  · simp [unitWeight, ht]
  · rcases bits (c u) with hc|hc
    · simpa [unitWeight, ht, hc] using (h u.1).2
    · simpa [unitWeight, ht, hc, bit_twice] using (h u.1).1

variable [Fintype E]

def toggleCost (f : E → ℝ) {N : Counts E} (t : Bits (Copies N)) : ℝ :=
  ∑ u, if t u = 1 then f u.1 else 0

theorem labelWeight_product (J K : E → ℝ) {N : Counts E} (c : Bits (Copies N)) :
    labelWeight J K N (tally c) =
      (∏ u, unitWeight J K c u) / ∏ e, ((N e).factorial : ℝ) := by
  rw [labelWeight, prod_div_distrib, Fintype.prod_sigma]
  congr 1
  apply prod_congr rfl
  intro e _
  change J e ^ tally c e * K e ^ ((N - tally c) e) = _
  rw [← tally_second]
  have bits : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hu (i : Fin (N e)) : unitWeight J K c ⟨e,i⟩ =
      (if c ⟨e,i⟩ = 1 then J e else 1) *
      (if second c ⟨e,i⟩ = 1 then K e else 1) := by
    rcases bits (c ⟨e,i⟩) with h|h <;> simp [unitWeight, second, h]
  simp only [hu, prod_mul_distrib, ← prod_filter, prod_const, tally]

theorem labelWeight_nonneg {J K : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    {N : Counts E} (c : Bits (Copies N)) : 0 ≤ labelWeight J K N (tally c) := by
  rw [labelWeight_product]
  exact div_nonneg (prod_nonneg fun u _ => unitWeight_nonneg hJ hK c u)
    (prod_nonneg fun _ _ => Nat.cast_nonneg _)

theorem labelWeight_distortion {J K f : E → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (h : ComparableBonds J K f)
    {N : Counts E} (c t : Bits (Copies N)) :
    labelWeight J K N (tally c) ≤
      Real.exp (toggleCost f t) * labelWeight J K N (tally (c+t)) := by
  rw [labelWeight_product, labelWeight_product, ← mul_div_assoc, toggleCost, Real.exp_sum,
    ← prod_mul_distrib]
  exact div_le_div_of_nonneg_right (prod_le_prod (fun u _ => unitWeight_nonneg hJ hK c u)
    (fun u _ => unitWeight_toggle h c t u)) (prod_nonneg fun _ _ => Nat.cast_nonneg _)

variable [DecidableEq V]

/-- Event determined by the uncoloured total alone. -/
def CheapToggle (G : Bonds E V) (D : Bits V) (f : E → ℝ) (R : ℝ) (N : Counts E) : Prop :=
  ∃ t : Bits (Copies N), (G.unroll N).boundary t = D ∧ toggleCost f t ≤ R


/-- A total-dependent nonnegative test is allowed if its value pays for
one choice of toggle on that total. -/
theorem fixed_total_soft_switch [DecidableEq E] (G : Bonds E V) (J K f : E → ℝ)
    (A B D : Bits V) (N : Counts E) (F : Counts E → ℝ) {M : ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (h : ComparableBonds J K f)
    (hM : 0 ≤ M) (hF : 0 ≤ F N)
    (ht : 0 < F N → ∃ t : Bits (Copies N),
      (G.unroll N).boundary t = D ∧ Real.exp (toggleCost f t) * F N ≤ M) :
    (∑ n ∈ splits N, pairTerm G J K A B (fun n m => F (n+m)) (n,N-n)) ≤
      M * ∑ n ∈ splits N, pairTerm G J K (A+D) (B+D) (fun _ _ => 1) (n,N-n) := by
  rw [split_eq_color, split_eq_color]
  rcases hF.eq_or_lt with hzero|hpos
  · simp only [tally_add_second, ← hzero, mul_zero, mul_one]
    apply le_trans (b := 0)
    · simp [restricted]
    · apply mul_nonneg hM
      apply sum_nonneg
      intro c _
      unfold restricted
      split
      · exact labelWeight_nonneg hJ hK c
      · exact le_rfl
  obtain ⟨t, hD, hc⟩ := ht hpos
  rw [← (toggle t).sum_comp (fun c => restricted (G.unroll N) (A+D) (B+D)
    (fun x => labelWeight J K N (tally x) * 1) c), mul_sum]
  apply sum_le_sum
  intro c _
  simp only [restricted, tally_add_second, mul_one, toggle, Equiv.coe_fn_mk,
    ← source_change _ A B D c t hD]
  split
  · calc
      _ ≤ (Real.exp (toggleCost f t) * labelWeight J K N (tally (c+t))) * F N :=
        mul_le_mul_of_nonneg_right (labelWeight_distortion hJ hK h c t) hF
      _ = Real.exp (toggleCost f t) * F N * labelWeight J K N (tally (c+t)) :=
        mul_right_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (labelWeight_nonneg hJ hK _)
  · simp

theorem hasSum_splits [DecidableEq E] (F : Counts E × Counts E → ℝ) (hF : Summable F) :
    HasSum (fun N => ∑ n ∈ splits N, F (n, N-n)) (∑' p, F p) := by
  refine (hF.hasSum.tsum_fiberwise (fun p => p.1 + p.2)).congr_fun (fun N => ?_)
  symm
  change (∑' p : {p : Counts E × Counts E // p.1 + p.2 = N}, F p.1) = _
  rw [← (splitEquiv N).tsum_eq, tsum_fintype]
  exact sum_coe_sort (splits N) (fun n => F (n, N - n))

theorem soft_switch (G : Bonds E V) (J K f : E → ℝ)
    (A B D : Bits V) (F : Counts E → ℝ) {L M : ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (h : ComparableBonds J K f)
    (hM : 0 ≤ M) (hF : ∀ N, 0 ≤ F N) (hL : ∀ N, |F N| ≤ L)
    (ht : ∀ N, 0 < F N → ∃ t : Bits (Copies N),
      (G.unroll N).boundary t = D ∧ Real.exp (toggleCost f t) * F N ≤ M) :
    pairW G J K A B (fun n m => F (n+m)) ≤
      M * (correlation G J (A+D) * correlation G K (B+D)) := by
  rw [← pairW_one, pairW, pairW, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (mul_pos (Z_pos G J hJ) (Z_pos G K hK)).le
  exact hasSum_le (fun N => fixed_total_soft_switch G J K f A B D N F hJ hK h hM (hF N) (ht N))
    (hasSum_splits _ (summable_pairTerm G J A K B _ (fun n m => hL (n+m))))
    ((hasSum_splits _ (summable_pairTerm G J (A+D) K (B+D) _
      (fun _ _ => le_of_eq abs_one))).mul_left M)

/-- Equation (softtoggle). The actual couplings may vanish on any
family of bonds. They need only be comparable on each bond. -/
theorem cheap_toggle_bound (G : Bonds E V) (J K f : E → ℝ)
    (A B D : Bits V) (R : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (h : ComparableBonds J K f) :
    pairW G J K A B (onTotal (CheapToggle G D f R) (fun _ _ => 1)) ≤
      Real.exp R * (correlation G J (A+D) * correlation G K (B+D)) := by
  refine soft_switch G J K f A B D (fun N => if CheapToggle G D f R N then 1 else 0)
    (L := 1) hJ hK h (Real.exp_pos _).le ?_ ?_ ?_
  · intro N
    by_cases hh : CheapToggle G D f R N <;> simp [hh]
  · intro N
    by_cases hh : CheapToggle G D f R N <;> simp [hh]
  · intro N hN
    by_cases hh : CheapToggle G D f R N
    · obtain ⟨t, hD, hc⟩ := hh
      exact ⟨t, hD, by simpa [show CheapToggle G D f R N from ⟨t,hD,hc⟩] using hc⟩
    · simp [hh] at hN

end
end IsingCurrent
