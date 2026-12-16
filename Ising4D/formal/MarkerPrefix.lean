import Ising4D.formal.TestedMarker
import Ising4D.formal.Residual

/-!
# Integrating each independent supplement at a fixed first current

Set m_i(n) to the vacuum average of the i-th local marker on n+k.
Every earlier factor now depends only on n. Iterated integration of
fresh supplements therefore reduces the residual to a product of
1 - α m_i(n). Neither independence of the markers under the original
law nor a conditional mixing assertion is used.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- Inner test cutoff, local detector level, outer cutoff, minimum
mark radius, and a finitely supported weight. -/
structure MarkerBand (V : Type*) where
  inner : ℕ
  detector : ℕ
  outer : ℕ
  lower : ℕ
  sites : Finset V
  weight : V → ℝ

def MarkerBand.Positive (b : MarkerBand V) : Prop :=
  ∀ z ∈ b.sites, 0 ≤ b.weight z

def MarkerBand.visible (b : MarkerBand V) (G : Bonds E V) (d : V → ℕ) (e : E) : Prop :=
  ¬ Detector.belt G d b.detector b.outer e

def MarkerBand.value (b : MarkerBand V) (G : Bonds E V) (d : V → ℕ) (T : ℝ)
    (N : Counts E) : ℝ :=
  cappedMarker G d b.detector b.outer b.sites b.weight T N

theorem MarkerBand.value_abs (b : MarkerBand V) (G : Bonds E V) (d : V → ℕ)
    {T : ℝ} (hw : b.Positive) (hT : 0 ≤ T) (N : Counts E) :
    |b.value G d T N| ≤ T := by
  obtain ⟨hlo,hhi⟩ := cappedMarker_bounds G d b.detector b.outer b.sites b.weight T hw hT N
  exact (abs_of_nonneg hlo).trans_le hhi

variable [Fintype E] [DecidableEq V]

def markerMean (G : Bonds E V) (J : E → ℝ) (d : V → ℕ) (b : MarkerBand V) (T : ℝ)
    (n : Counts E) : ℝ :=
  observe G J 0 (fun k => b.value G d T (n+k))

theorem markerMean_bounds (G : Bonds E V) (J : E → ℝ) (d : V → ℕ)
    (b : MarkerBand V) {T : ℝ} (hJ : ∀ e, 0 ≤ J e) (hw : b.Positive)
    (hT : 0 ≤ T) (n : Counts E) :
    0 ≤ markerMean G J d b T n ∧ markerMean G J d b T n ≤ T := by
  refine ⟨observe_nonneg G J 0 hJ (fun k =>
    (cappedMarker_bounds _ _ _ _ _ _ _ hw hT (n+k)).1),?_⟩
  have hu := observe_abs_le G J 0 hJ (F := fun k => b.value G d T (n+k))
    (fun k => b.value_abs G d hw hT (n+k))
  rw [correlation_zero _ _ hJ,one_mul] at hu
  exact (le_abs_self _).trans hu

theorem markerMean_observes (G : Bonds E V) (J : E → ℝ) (d : V → ℕ)
    (b : MarkerBand V) (T : ℝ) :
    Observes (b.visible G d) (markerMean G J d b T) := by
  intro n n' he
  apply congrArg (observe G J 0)
  funext k
  exact cappedMarker_observes G d _ _ _ _ T (n+k) (n'+k)
    (fun e h => by rw [Pi.add_apply,Pi.add_apply,he e h])

def prefixWeight (G : Bonds E V) (J : E → ℝ) (d : V → ℕ)
    (b : ℕ → MarkerBand V) (T α : ℝ) (i : ℕ) (n : Counts E) : ℝ :=
  IsingResidual.residual α (fun j => markerMean G J d (b j) T n) i

theorem prefixWeight_zero (G : Bonds E V) (J : E → ℝ) (d : V → ℕ)
    (b : ℕ → MarkerBand V) (T α : ℝ) (n : Counts E) :
    prefixWeight G J d b T α 0 n = 1 := by simp [prefixWeight,IsingResidual.residual]

theorem prefixWeight_succ (G : Bonds E V) (J : E → ℝ) (d : V → ℕ)
    (b : ℕ → MarkerBand V) (T α : ℝ) (i : ℕ) (n : Counts E) :
    prefixWeight G J d b T α (i+1) n =
      prefixWeight G J d b T α i n * (1 - α * markerMean G J d (b i) T n) :=
  prod_range_succ _ _

theorem prefixWeight_bounds (G : Bonds E V) (J : E → ℝ) (d : V → ℕ)
    (b : ℕ → MarkerBand V) {T α : ℝ} (i : ℕ) (hJ : ∀ e, 0 ≤ J e)
    (hw : ∀ j < i, (b j).Positive) (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1)
    (n : Counts E) : 0 ≤ prefixWeight G J d b T α i n ∧ prefixWeight G J d b T α i n ≤ 1 := by
  apply IsingResidual.capped
  intro j hj
  obtain ⟨hl,hu⟩ := markerMean_bounds G J d (b j) hJ (hw j hj) hT n
  exact ⟨mul_nonneg hα hl,(mul_le_mul_of_nonneg_left hu hα).trans hc⟩

theorem prefixWeight_observes (G : Bonds E V) (J : E → ℝ) (d : V → ℕ)
    (b : ℕ → MarkerBand V) (T α : ℝ) (i : ℕ) (I : E → Prop)
    (hI : ∀ j < i, ∀ e, (b j).visible G d e → I e) :
    Observes I (prefixWeight G J d b T α i) := by
  intro n n' he
  unfold prefixWeight IsingResidual.residual
  apply prod_congr rfl
  intro j hj
  exact congrArg (fun x => 1 - α*x) (markerMean_observes G J d (b j) T n n'
    (fun e h => he e (hI j (mem_range.mp hj) e h)))

/-- Exact telescope with no distributional requirement on the
functions m_i of the first current. -/
theorem prefixWeight_telescope (G : Bonds E V) (J : E → ℝ) (d : V → ℕ)
    (b : ℕ → MarkerBand V) (T α : ℝ) (i : ℕ) (n : Counts E) :
    1 = prefixWeight G J d b T α i n +
      α * ∑ j ∈ range i, prefixWeight G J d b T α j n * markerMean G J d (b j) T n :=
  IsingResidual.telescope _ _ _

/-- At a fixed first current, integrate the newly introduced
supplement while keeping every preceding factor. -/
theorem prefixWeight_step (G : Bonds E V) (J : E → ℝ) (d : V → ℕ)
    (b : ℕ → MarkerBand V) {T α : ℝ} (i : ℕ) (n : Counts E) (hJ : ∀ e, 0 ≤ J e)
    (hw : (b i).Positive) (hT : 0 ≤ T) :
    observe G J 0 (fun k => prefixWeight G J d b T α i n *
      (1 - α * (b i).value G d T (n+k))) = prefixWeight G J d b T α (i+1) n := by
  rw [observe_const_mul,prefixWeight_succ]
  have hb (k) : |α * (b i).value G d T (n+k)| ≤ |α| * T := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((b i).value_abs G d hw hT (n+k)) (abs_nonneg _)
  rw [observe_sub G J _ _ _ (fun _ => le_of_eq abs_one) hb,observe_one,correlation_zero _ _ hJ,
    observe_const_mul]
  rfl

/-- Changes of supplement laws incur the sum of their individual
errors. No product of approximate normalising constants is used. -/
theorem prefixWeight_compare (G : Bonds E V) (J L : E → ℝ) (d : V → ℕ)
    (b : ℕ → MarkerBand V) {T α : ℝ} (i : ℕ) (n : Counts E) (hJ : ∀ e, 0 ≤ J e)
    (hL : ∀ e, 0 ≤ L e) (hw : ∀ j < i, (b j).Positive)
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1)
    (ε : ℕ → ℝ) (he : ∀ j < i, |α * markerMean G J d (b j) T n -
      α * markerMean G L d (b j) T n| ≤ ε j) :
    |prefixWeight G J d b T α i n - prefixWeight G L d b T α i n| ≤ ∑ j ∈ range i, ε j := by
  induction i with
  | zero => simp [prefixWeight_zero]
  | succ i ih =>
    have hw' : ∀ j < i, (b j).Positive := fun j hj => hw j (Nat.lt_succ_of_lt hj)
    have h₁ := ih hw' (fun j hj => he j (Nat.lt_succ_of_lt hj))
    have h₂ := he i (Nat.lt_succ_self _)
    have hL' := prefixWeight_bounds G L d b i hL hw' hT hα hc n
    have hJ' := markerMean_bounds G J d (b i) hJ (hw i (Nat.lt_succ_self _)) hT n
    have hle : 0 ≤ 1 - α * markerMean G J d (b i) T n :=
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hJ'.2 hα).trans hc)
    have hcrit (u v s t : ℝ) : u * (1-s) - v * (1-t) = (u-v) * (1-s) - v * (s-t) := by ring
    rw [prefixWeight_succ,prefixWeight_succ,hcrit,sum_range_succ]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hle,abs_of_nonneg hL'.1]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (mul_nonneg hα hJ'.1))).trans h₁)
      ((mul_le_of_le_one_left (abs_nonneg _) hL'.2).trans h₂)

variable [Fintype V]

/-- Integrate a fresh supplement for an arbitrary uniformly bounded
test depending jointly on the first current and its endpoint. -/
theorem testedMarker_mean (G : Bonds E V) (J : E → ℝ) (X : Set V)
    (a : V) (h : V → ℝ) (d : V → ℕ) (b : MarkerBand V) {T : ℝ}
    (Ψ : V → Counts E → ℝ) (hw : b.Positive) (hT : 0 ≤ T)
    {Z : ℝ} (hb : ∀ y n, |Ψ y n| ≤ Z) :
    testedMarker G J X a h d b.detector b.outer b.sites b.weight T Ψ =
      terminalObserve G J X a h (fun y n => markerMean G J d b T n * Ψ y n) := by
  rw [testedMarker,terminalObserve_eq_sum]
  apply sum_congr rfl
  intro y _
  apply congrArg (terminalWeight h X a y * ·)
  have hval (n k) : |b.value G d T (n+k) * Ψ y n| ≤ T * Z := by
    rw [abs_mul]
    exact mul_le_mul (b.value_abs G d hw hT _) (hb y n) (abs_nonneg _) hT
  unfold MarkerBand.value at hval
  rw [pairW_observe G J J _ _ _ hval]
  apply congrArg (observe G J (pair a y))
  funext n
  exact observe_mul_const G J 0 (fun k => b.value G d T (n+k)) (Ψ y n)

end
end IsingCurrent
