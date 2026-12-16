import Ising4D.formal.MarkerPrefix

/-!
# Tested residual expansion on a finite current law

Each prefix is integrated against the original unnormalised mass.
A terminal with a zero row is allowed. The recurrence is exact for
joint tests of the terminal and the whole first current.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V] [Fintype V]
variable (G : Bonds E V) (J : E → ℝ) (X : Set V) (a : V) (h : V → ℝ)
variable (d : V → ℕ) (b : ℕ → MarkerBand V)

/-- The first-current measure with the earlier factors inserted. -/
def prefixObserve (T α : ℝ) (i : ℕ) (Ψ : V → Counts E → ℝ) : ℝ :=
  terminalObserve G J X a h
    (fun y n => prefixWeight G J d b T α i n * Ψ y n)

/-- The i-th term in the expansion, with a single fresh supplement. -/
def prefixLoad (T α : ℝ) (i : ℕ) (Ψ : V → Counts E → ℝ) : ℝ :=
  testedMarker G J X a h d (b i).detector (b i).outer (b i).sites (b i).weight T
    (fun y n => prefixWeight G J d b T α i n * Ψ y n)

def prefixMass (T α : ℝ) (i : ℕ) : ℝ :=
  prefixObserve G J X a h d b T α i (fun _ _ => 1)

omit [Fintype V] in
theorem prefixMass_eq (T α : ℝ) (i : ℕ) :
    prefixMass G J X a h d b T α i =
      terminalObserve G J X a h (fun _ => prefixWeight G J d b T α i) := by
  simp only [prefixMass,prefixObserve,mul_one]

omit [Fintype V] in
theorem prefixObserve_zero (T α : ℝ) (Ψ : V → Counts E → ℝ) :
    prefixObserve G J X a h d b T α 0 Ψ = terminalObserve G J X a h Ψ := by
  simp only [prefixObserve,prefixWeight_zero,one_mul]

omit [Fintype V] in
theorem prefixMass_zero (T α : ℝ) :
    prefixMass G J X a h d b T α 0 = terminalRow G J X a h := by
  rw [prefixMass,prefixObserve_zero,terminalObserve_one]

variable {T α Z : ℝ}

theorem prefixObserve_step (i : ℕ) (Ψ : V → Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hw : ∀ j < i+1, (b j).Positive) (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1)
    (hΨ : ∀ y n, |Ψ y n| ≤ Z) :
    prefixObserve G J X a h d b T α (i+1) Ψ =
      prefixObserve G J X a h d b T α i Ψ - α * prefixLoad G J X a h d b T α i Ψ := by
  let F := fun y n => prefixWeight G J d b T α i n * Ψ y n
  have hF (y n) : |F y n| ≤ Z := by
    obtain ⟨hl,hu⟩ := prefixWeight_bounds G J d b i hJ
      (fun j hj => hw j (Nat.lt_succ_of_lt hj)) hT hα hc n
    unfold F
    rw [abs_mul,abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hΨ y n)
  have hv := hw i (Nat.lt_succ_self i)
  have hL (y n) : |α * (markerMean G J d (b i) T n * F y n)| ≤ α * (T * Z) := by
    obtain ⟨hl,hu⟩ := markerMean_bounds G J d (b i) hJ hv hT n
    rw [abs_mul,abs_mul,abs_of_nonneg hα,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu (hF y n) (abs_nonneg _) hT) hα
  rw [prefixLoad,testedMarker_mean G J X a h d (b i) F hv hT hF]
  simp only [prefixObserve,terminalObserve_eq_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [mul_left_comm α,← mul_sub,← observe_const_mul G J (pair a y) α,
    ← observe_sub _ _ _ _ _ (hF y) (hL y)]
  apply congrArg (terminalWeight h X a y * ·)
  apply congrArg (observe G J (pair a y))
  funext n
  unfold F
  rw [prefixWeight_succ]
  ring

theorem prefixObserve_telescope (i : ℕ) (Ψ : V → Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hw : ∀ j < i, (b j).Positive) (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1)
    (hΨ : ∀ y n, |Ψ y n| ≤ Z) :
    terminalObserve G J X a h Ψ =
      prefixObserve G J X a h d b T α i Ψ +
        α * ∑ j ∈ range i, prefixLoad G J X a h d b T α j Ψ := by
  induction i with
  | zero => simp [prefixObserve_zero]
  | succ i ih =>
    rw [prefixObserve_step G J X a h d b i Ψ hJ hw hT hα hc hΨ,sum_range_succ]
    apply (ih (fun j hj => hw j (Nat.lt_succ_of_lt hj))).trans
    ring

theorem prefixMass_bounds (i : ℕ) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ y, 0 ≤ h y)
    (hw : ∀ j < i, (b j).Positive) (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1) :
    0 ≤ prefixMass G J X a h d b T α i ∧
      prefixMass G J X a h d b T α i ≤ terminalRow G J X a h := by
  rw [prefixMass_eq,terminalObserve_eq_sum,terminalRow_eq_sum]
  have hp := prefixWeight_bounds G J d b i hJ hw hT hα hc
  constructor
  · exact sum_nonneg fun y _ => mul_nonneg (terminalWeight_nonneg hh _ _ _)
      (observe_nonneg _ _ _ hJ fun n => (hp n).1)
  · apply sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ (terminalWeight_nonneg hh _ _ _)
    rw [← observe_one]
    exact observe_mono _ _ _ hJ (fun n => (abs_of_nonneg (hp n).1).trans_le (hp n).2)
      (fun _ => le_of_eq abs_one) (fun n => (hp n).2)

/-- Uniform bound on the tested remainder, retaining the exact masked
mass before it is compared to fuller graphs. -/
theorem prefixObserve_abs (i : ℕ) (Ψ : V → Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ y, 0 ≤ h y) (hw : ∀ j < i, (b j).Positive) (hT : 0 ≤ T)
    (hα : 0 ≤ α) (hc : α*T ≤ 1) (hΨ : ∀ y n, |Ψ y n| ≤ Z) :
    |prefixObserve G J X a h d b T α i Ψ| ≤ prefixMass G J X a h d b T α i * Z := by
  rw [prefixObserve,prefixMass_eq,terminalObserve_eq_sum,terminalObserve_eq_sum,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  rw [abs_mul,abs_of_nonneg (terminalWeight_nonneg hh X a y),mul_assoc,← observe_mul_const]
  apply mul_le_mul_of_nonneg_left _ (terminalWeight_nonneg hh _ _ _)
  have hp := prefixWeight_bounds G J d b i hJ hw hT hα hc
  apply observe_abs_mono _ _ _ hJ (M := |Z|)
  · intro n
    rw [abs_mul,abs_of_nonneg (hp n).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp n).2
  · intro n
    rw [abs_mul,abs_of_nonneg (hp n).1]
    exact mul_le_mul_of_nonneg_left (hΨ y n) (hp n).1

omit [Fintype V] in
theorem observe_weighted_sum {ι : Type*} (A : Bits V) (P : Finset ι)
    (w : ι → ℝ) (F : ι → Counts E → ℝ)
    (hb : ∀ i ∈ P, ∃ M, ∀ n, |F i n| ≤ M) :
    observe G J A (fun n => ∑ i ∈ P, w i * F i n) =
      ∑ i ∈ P, w i * observe G J A (F i) := by
  have hs (i : ι) (hi : i ∈ P) :
      Summable (fun n => W G J A n * (w i * F i n)) := by
    obtain ⟨M,hM⟩ := hb i hi
    apply summable_observe G J A (M := |w i| * M)
    intro n
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM n) (abs_nonneg _)
  simp only [← observe_const_mul]
  simp only [observe_eq_tsum]
  rw [← Summable.tsum_finsetSum hs]
  simp only [mul_sum]

/-- Integrate the long arm first, preserving the short arm counts as a
parameter of the terminal test. This works for non-product functions. -/
theorem splitVisit_order (L : E → ℝ) (Y : Set V) (z : V)
    (Ψ : V → Counts E → Counts E → ℝ) (hL : ∀ e, 0 ≤ L e)
    (hb : ∀ y n k, |Ψ y n k| ≤ Z) :
    splitVisit G J L X Y a z h (fun y _ => Ψ y) =
      terminalWeight (fun _ => 1) X a z * observe G J (pair a z)
        (fun n => terminalObserve G L Y z h (fun y k => Ψ y n k)) := by
  have hf (y : V) (_ : y ∈ univ) :
      ∃ M, ∀ n, |observe G L (pair z y) (Ψ y n)| ≤ M :=
    ⟨_, fun n => observe_abs_le G L _ hL (hb y n)⟩
  simp only [splitVisit,terminalObserve_eq_sum]
  rw [observe_weighted_sum G J _ _ _ _ hf,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [armIntegral,pairW_observe _ _ _ _ _ _ (hb y),armWeight,mul_assoc]

/-- Separate observation of a product test. This identity is used only
after the joint comparison has already been established. -/
theorem splitVisit_product (L : E → ℝ) (Y : Set V) (z : V)
    (F : Counts E → ℝ) (H : V → Counts E → ℝ) {U : ℝ}
    (hF : ∀ n, |F n| ≤ U) (hH : ∀ y k, |H y k| ≤ Z) :
    splitVisit G J L X Y a z h (fun y _ n k => F n * H y k) =
      terminalWeight (fun _ => 1) X a z * observe G J (pair a z) F *
        terminalObserve G L Y z h H := by
  rw [splitVisit,terminalObserve_eq_sum,mul_sum]
  apply sum_congr rfl
  intro y _
  have hf (n k : Counts E) : |F n * H y k| ≤ U * Z := by
    rw [abs_mul]
    exact mul_le_mul (hF n) (hH y k) (abs_nonneg _) ((abs_nonneg _).trans (hF n))
  rw [armIntegral,pairW_observe _ _ _ _ _ _ hf,armWeight]
  simp only [observe_const_mul,observe_mul_const]
  ring

end
end IsingCurrent
