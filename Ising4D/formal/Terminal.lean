import Ising4D.formal.Observe
import Ising4D.formal.Deletion

/-!
# Terminal-weighted current comparisons

The nonnegative rule `h` includes its full-lattice denominator. This file
never recalculates it after changing strengths or deleting vertices. The
test can use the endpoint jointly with the observed current counts.

A designated site in `S` has zero mass even for a repeated pair. The mask
is separate from the strengths because setting all incident strengths to
zero alone would still assign mass one to a repeated pair. For the induced
complement supply `eraseSites G S J` as well as `S`.

The bond type is finite but the vertex type need not be finite. At a fixed
root the endpoint sum has finite support. This is a finite-volume statement,
with no assertion of infinite-volume convergence.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- Exclude deleted labels before forming the binary source mask. -/
def terminalWeight (h : V → ℝ) (S : Set V) (a y : V) : ℝ :=
  if a ∈ S ∨ y ∈ S then 0 else h y

theorem terminalWeight_nonneg {h : V → ℝ} (hh : ∀ y, 0 ≤ h y) (S : Set V) (a y : V) :
    0 ≤ terminalWeight h S a y := by
  unfold terminalWeight
  split
  · exact le_rfl
  · exact hh y

theorem terminalWeight_antitone {h : V → ℝ} (hh : ∀ y, 0 ≤ h y) (a y : V) :
    Antitone (fun S : Set V => terminalWeight h S a y) := by
  intro S T hST
  change S ⊆ T at hST
  change terminalWeight h T a y ≤ terminalWeight h S a y
  by_cases hT : a ∈ T ∨ y ∈ T
  · rw [show terminalWeight h T a y = 0 from if_pos hT]
    exact terminalWeight_nonneg hh _ _ _
  have hS : ¬(a ∈ S ∨ y ∈ S) :=
    fun hs => hT (hs.imp (fun ha => hST ha) (fun hy => hST hy))
  simp only [terminalWeight, if_neg hS, if_neg hT, le_refl]

theorem terminalWeight_absent (h : V → ℝ) (S : Set V) (a y : V) (hy : a ∈ S ∨ y ∈ S) :
    terminalWeight h S a y = 0 := if_pos hy

/-- Uniform and exponential tilts use `w = 1` and `w y = exp (λ · y)`,
respectively. The point mass uses `w y = 𝟙(y = y₀)`. -/
def scaledTerminal (w : V → ℝ) (C : ℝ) (y : V) : ℝ := w y / C

theorem scaledTerminal_nonneg (w : V → ℝ) (C : ℝ) (hw : ∀ y, 0 ≤ w y) (hC : 0 < C)
    (y : V) : 0 ≤ scaledTerminal w C y :=
  div_nonneg (hw y) hC.le

theorem scaledTerminal_tilt_nonneg (l : V → ℝ) (C : ℝ) (hC : 0 < C) (y : V) :
    0 ≤ scaledTerminal (fun y => Real.exp (l y)) C y :=
  scaledTerminal_nonneg _ _ (fun _ => (Real.exp_pos _).le) hC y

/-- Carry an absolute comparison through a decrease of the external
weight. There is no division by the small weight or the source mass. -/
theorem weighted_tv_bound {x y c d u v D : ℝ} (hv : 0 ≤ v) (huv : v ≤ u)
    (hx : |x| ≤ c) (hxy : |x-y| ≤ c-d+D*d) :
    |u*x-v*y| ≤ u*c-v*d+D*(v*d) := by
  rw [show u*x-v*y = (u-v)*x + v*(x-y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv), abs_of_nonneg hv]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr huv))
    (mul_le_mul_of_nonneg_left hxy hv)).trans_eq ?_
  ring

variable [Fintype E] [DecidableEq V]

/-- Possible terminals in a graph with finitely many bonds, including
an isolated root. Every further endpoint gives zero source mass. -/
def terminalSites (G : Bonds E V) (a : V) : Finset V :=
  insert a (univ.image G.left ∪ univ.image G.right)

theorem mass_of_not_terminalSites (G : Bonds E V) (J : E → ℝ) (a y : V)
    (hy : y ∉ terminalSites G a) (n : Counts E) : mass G J (pair a y) n = 0 := by
  have ha : y ≠ a := fun h => hy (h.symm ▸ mem_insert_self _ _)
  have he : G.inc y = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro e hm
    apply hy
    refine mem_insert_of_mem (mem_union.mpr ?_)
    rcases (G.mem_inc _ _).mp hm with h|h
    · exact Or.inl (mem_image.mpr ⟨e,mem_univ _,h.symm⟩)
    · exact Or.inr (mem_image.mpr ⟨e,mem_univ _,h.symm⟩)
  apply if_neg
  intro hb
  have hx := congrFun hb y
  simp [Bonds.boundary, he, pair, site, ha] at hx

theorem observe_of_not_terminalSites (G : Bonds E V) (J : E → ℝ) (a y : V)
    (hy : y ∉ terminalSites G a) (F : Counts E → ℝ) :
    observe G J (pair a y) F = 0 := by
  simp [observe, observedRaw, mass_of_not_terminalSites G J a y hy]

/-- Joint integration in the endpoint and in a single current. -/
def terminalObserve (G : Bonds E V) (J : E → ℝ) (S : Set V) (a : V)
    (h : V → ℝ) (F : V → Counts E → ℝ) : ℝ :=
  ∑ y ∈ terminalSites G a, terminalWeight h S a y * observe G J (pair a y) (F y)

def terminalRow (G : Bonds E V) (J : E → ℝ) (S : Set V) (a : V) (h : V → ℝ) : ℝ :=
  ∑ y ∈ terminalSites G a, terminalWeight h S a y * correlation G J (pair a y)

theorem terminalObserve_one (G : Bonds E V) (J : E → ℝ) (S : Set V) (a : V)
    (h : V → ℝ) : terminalObserve G J S a h (fun _ _ => 1) = terminalRow G J S a h := by
  simp only [terminalObserve, terminalRow, observe_one]

theorem terminalObserve_hasSum (G : Bonds E V) (J : E → ℝ) (S : Set V) (a : V)
    (h : V → ℝ) (F : V → Counts E → ℝ) :
    HasSum (fun y => terminalWeight h S a y * observe G J (pair a y) (F y))
      (terminalObserve G J S a h F) := by
  exact hasSum_sum_of_ne_finset_zero fun y hy =>
    by rw [observe_of_not_terminalSites _ _ _ _ hy, mul_zero]

theorem terminalRow_hasSum (G : Bonds E V) (J : E → ℝ) (S : Set V) (a : V)
    (h : V → ℝ) :
    HasSum (fun y => terminalWeight h S a y * correlation G J (pair a y))
      (terminalRow G J S a h) := by
  simpa only [observe_one, terminalObserve_one] using
    terminalObserve_hasSum G J S a h (fun _ _ => 1)

theorem terminalObserve_eq_sum [Fintype V] (G : Bonds E V) (J : E → ℝ) (S : Set V)
    (a : V) (h : V → ℝ) (F : V → Counts E → ℝ) :
    terminalObserve G J S a h F = ∑ y, terminalWeight h S a y * observe G J (pair a y) (F y) := by
  rw [← (terminalObserve_hasSum _ _ _ _ _ _).tsum_eq, tsum_fintype]

theorem terminalRow_eq_sum [Fintype V] (G : Bonds E V) (J : E → ℝ) (S : Set V)
    (a : V) (h : V → ℝ) :
    terminalRow G J S a h = ∑ y, terminalWeight h S a y * correlation G J (pair a y) := by
  rw [← (terminalRow_hasSum _ _ _ _ _).tsum_eq, tsum_fintype]

theorem terminalRow_nonneg (G : Bonds E V) (J : E → ℝ) (S : Set V) (a : V)
    (h : V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ y, 0 ≤ h y) :
    0 ≤ terminalRow G J S a h :=
  sum_nonneg fun y _ => mul_nonneg (terminalWeight_nonneg hh S a y)
    (correlation_nonneg G J (pair a y) hJ)

theorem terminalRow_mono (G : Bonds E V) (J K : E → ℝ) (S T : Set V) (a : V)
    (h : V → ℝ) (hK : ∀ e, 0 ≤ K e) (hKJ : K ≤ J) (hST : S ⊆ T)
    (hh : ∀ y, 0 ≤ h y) : terminalRow G K T a h ≤ terminalRow G J S a h :=
  sum_le_sum fun y _ => mul_le_mul (terminalWeight_antitone hh a y hST)
    (correlation_mono_strengths G J K _ hK hKJ) (correlation_nonneg G K _ hK)
    (terminalWeight_nonneg hh S a y)

/-- Identification with the paper's deleted-site row. -/
theorem terminalRow_remaining (G : Bonds E V) (J : E → ℝ) (S : Set V) (a : V)
    (h : V → ℝ) :
    terminalRow G (eraseSites G S J) S a h = ∑' y, h y * remaining G J S a y := by
  rw [← (terminalRow_hasSum _ _ _ _ _).tsum_eq]
  refine tsum_congr fun y => ?_
  by_cases hy : a ∈ S ∨ y ∈ S <;> simp [terminalWeight, remaining, hy]

theorem terminalRow_scale (G : Bonds E V) (J : E → ℝ) (S : Set V) (a : V)
    (w : V → ℝ) (C : ℝ) :
    terminalRow G J S a (scaledTerminal w C) = terminalRow G J S a w / C := by
  unfold terminalRow
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : a ∈ S ∨ y ∈ S
  · simp [terminalWeight, hy]
  · simp only [terminalWeight, if_neg hy, scaledTerminal, div_eq_mul_inv]
    ac_rfl

theorem terminalRow_point (G : Bonds E V) (J : E → ℝ) (S : Set V) (a y : V)
    (C : ℝ) :
    terminalRow G J S a (scaledTerminal (fun x => if x = y then 1 else 0) C) =
      if a ∈ S ∨ y ∈ S then 0 else correlation G J (pair a y) / C := by
  rw [terminalRow_scale, ← (terminalRow_hasSum _ _ _ _ _).tsum_eq,
    tsum_eq_single y]
  · by_cases hy : a ∈ S ∨ y ∈ S <;> simp [terminalWeight, hy]
  · intro x hx
    by_cases hu : a ∈ S ∨ x ∈ S <;> simp [terminalWeight, hx, hu]

/-- Projection domination for a terminal that is retained in the test.
Even the label mask may shrink between the two systems. -/
theorem terminal_sgdom (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (S T : Set V) (a : V) (h : V → ℝ) (F : V → Counts E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (hKJ : K ≤ J) (hI : ∀ e, I e → K e = J e)
    (hST : S ⊆ T) (hh : ∀ y, 0 ≤ h y) (hF : ∀ y, Observes I (F y))
    (hPos : ∀ y n, 0 ≤ F y n) {M : ℝ} (hBound : ∀ y n, |F y n| ≤ M) :
    partition_ratio G J K I * terminalObserve G K T a h F ≤
      terminalObserve G J S a h F := by
  unfold terminalObserve
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul (terminalWeight_antitone hh a y hST)
    (sgdom G J K I (pair a y) (F y) hK hKJ hI (hF y) (hPos y) (hBound y))
    (mul_nonneg (partition_ratio_pos G J K I (fun e => (hK e).trans (hKJ e)) hK).le
      (observe_nonneg _ _ _ hK (hPos y))) (terminalWeight_nonneg hh S a y)

/-- The signed total variation bound after summing the given terminal
weights. Both the first and second source sets may be empty. -/
theorem terminal_sgdom_tv (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (S T : Set V) (a : V) (h : V → ℝ) (F : V → Counts E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (hKJ : K ≤ J) (hI : ∀ e, I e → K e = J e)
    (hST : S ⊆ T) (hh : ∀ y, 0 ≤ h y) (hF : ∀ y, Observes I (F y))
    (hBound : ∀ y n, |F y n| ≤ 1) :
    |terminalObserve G J S a h F - terminalObserve G K T a h F| ≤
      terminalRow G J S a h - terminalRow G K T a h +
        2 * (1 - partition_ratio G J K I) * terminalRow G K T a h := by
  have hJ (e : E) := (hK e).trans (hKJ e)
  unfold terminalObserve terminalRow
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun y _ => ?_
  have hx := observe_abs_le G J (pair a y) hJ (hBound y)
  rw [mul_one] at hx
  exact weighted_tv_bound (terminalWeight_nonneg hh T a y)
    (terminalWeight_antitone hh a y hST) hx (sgdom_tv G J K I _ _ hK hKJ hI (hF y) (hBound y))

/-- Terminal comparison with the observed support and the changed support
separated. An arbitrary nonnegative rule and a joint test are allowed. -/
theorem terminal_tv_crossing (G : Bonds E V) (J K : E → ℝ) (I O : E → Prop)
    (L R : V → Prop) (S T : Set V) (a : V) (h : V → ℝ) (F : V → Counts E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (hKJ : K ≤ J) (hO : ∀ e, ¬O e → K e = J e)
    (hIO : ∀ e, I e → ¬O e) (hi : ∀ e, I e → L (G.left e))
    (ho : ∀ e, O e → R (G.left e)) (hST : S ⊆ T) (hh : ∀ y, 0 ≤ h y)
    (hF : ∀ y, Observes I (F y)) (hBound : ∀ y n, |F y n| ≤ 1) :
    |terminalObserve G J S a h F - terminalObserve G K T a h F| ≤
      terminalRow G J S a h - terminalRow G K T a h +
        2 * pairW G J (eraseBonds (fun e => I e ∨ O e) J) 0 0
          (onTotal (fun N => ¬Separated G N L R) (fun _ _ => 1)) * terminalRow G K T a h := by
  apply (terminal_sgdom_tv G J K I S T a h F hK hKJ
    (fun e he => hO _ (hIO e he)) hST hh hF hBound).trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (partition_ratio_crossing G J K I O L R hK hKJ hO hIO hi ho) zero_le_two)
    (terminalRow_nonneg G K T a h hK hh)

end
end IsingCurrent
