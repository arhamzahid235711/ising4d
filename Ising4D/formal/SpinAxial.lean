import Ising4D.formal.TemperatureSpin
import Ising4D.formal.SharpExit
import Ising4D.formal.LogBubble

/-!
# The axial input and its range on the free spin model

The spin comparison and the reflected lower inequality are hypotheses
in this file. The initial positive lower bound and the consequences inside
their range are proved directly for the infinite-volume correlations.
-/

namespace IsingLattice
noncomputable section
open Finset Real Filter IsingCurrent
open scoped Topology

variable {A b β : ℝ} {n₀ : ℕ}

theorem free_griffiths (hβ : 0 ≤ β) (P Q : CurrentSwitch.Bits Site) :
    freeCorr β P * freeCorr β Q ≤ freeCorr β (P+Q) := by
  apply le_of_tendsto_of_tendsto' ((finiteCorr_tendsto hβ P).mul (finiteCorr_tendsto hβ Q))
    (finiteCorr_tendsto hβ (P+Q))
  intro S
  exact griffiths (graph S) (fun _ => β) P Q (fun _ => hβ)

theorem G_chain (hβ : 0 ≤ β) (u v : Site) :
    G β u * G β (v-u) ≤ G β v := by
  have hh := free_griffiths hβ (pair 0 u) (pair u v)
  have hpair : pair 0 u + pair u v = pair 0 v := by
    rw [pair,pair,pair, ← add_assoc, CurrentSwitch.add_cancel]
  rw [hpair,freeCorr_pair hβ u v] at hh
  exact hh

theorem G_axis_pos (hβ : 0 < β) (n : ℕ) : 0 < G β (axis n) := by
  induction n with
  | zero => simp [G_zero hβ.le]
  | succ n ih =>
    have he : axis (n+1) - axis n = step 0 := by
      ext i
      by_cases hi : i = 0 <;> simp [axis, step, hi]
    have h := G_chain hβ.le (axis n) (axis (n+1))
    rw [he] at h
    exact (mul_pos ih (G_step_pos hβ 0)).trans_le h

/-- One fixed lower bound works throughout the near-critical interval. -/
def initialAxis (n₀ : ℕ) : ℝ := G (betaC/2) (axis (max 8 n₀))

theorem initialAxis_pos (n₀ : ℕ) : 0 < initialAxis n₀ :=
  G_axis_pos (half_pos critical_point_bounds.1) _

theorem initialAxis_le (hβ : betaC/2 ≤ β) (h : AxialLower (G β))
    (k : ℕ) (hk : k ≤ max 8 n₀) : initialAxis n₀ ≤ G β (axis k) :=
  (G_mono (half_pos critical_point_bounds.1).le hβ _).trans (axis_antitone h hk)

/-- The input used in (dp), in terms of existence of a finite witness.
If there is no witness at 4B then the range 4n ≤ L is available for
all n ≤ B. The statement does not require the inequality at a first
radius of strict contraction. -/
def SharpAxial (n₀ : ℕ) (b : ℝ) : Prop :=
  ∀ β ∈ Set.Icc (betaC/2) betaC, ∀ B : ℕ, ¬ AtSharpScale β (4*B) →
    AxialInput (G β) n₀ B b

def NearAxial : Prop :=
  ∀ β ∈ Set.Icc (betaC/2) betaC, AxialLower (G β)

theorem axial_at_scale (hm : NearAxial) (hdp : SharpAxial n₀ b)
    (hc : β ∈ Set.Icc (betaC/2) betaC) (i : ℕ)
    (hi : ¬ AtSharpScale β (4*scale i)) :
    hardyConstant b (initialAxis n₀) ≤ axial (G β) i * partialSum (axial (G β)) i := by
  have h := hm β hc
  exact axial_product h (G_zero ((half_pos critical_point_bounds.1).le.trans hc.1))
    (initialAxis_pos _) (initialAxis_le hc.1 h) (hdp β hc _ hi) _ le_rfl

theorem G_axis_bounded (hIR : InfraredMajorant β A) (hβ : 0 ≤ β) (i : ℕ) :
    axial (G β) i ≤ A := by
  have hx : scale i ≤ maxRadius (axis (scale i)) := by
    have := (mem_box.mp (maxRadius_le.mp (le_refl (maxRadius (axis (scale i)))))) 0
    simpa [axis] using this.2
  have hx' : (scale i : ℝ) ≤ 1 + (maxRadius (axis (scale i)) : ℝ) :=
    (Nat.cast_le.mpr hx).trans (by linarith)
  rw [axial, mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx' 2)
    (G_nonneg hβ _)).trans (hIR _)

theorem axial_sum_upper (hIR : InfraredMajorant β A) (hβ : 0 ≤ β) (i : ℕ) :
    partialSum (axial (G β)) i ≤ ((i : ℝ) + 1) * A := by
  calc
    _ ≤ ∑ _k ∈ range (i+1), A := sum_le_sum fun k _ => G_axis_bounded hIR hβ k
    _ = _ := by simp

/-- A dyadic block supplies the required lower bound on χ before
the first small finite-set exit. -/
theorem axis_row_lower (h : AxialLower (G β)) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (i : ℕ) :
    (2:ℝ)^(2*i) * axial (G β) i ≤ 64 * chi β := by
  have hh : ∑ _x ∈ block (2^i), G β (axis (scale i)) ≤
      ∑ x ∈ block (2^i), G β x := by
    apply sum_le_sum
    intro x hx
    have h₁ := l1_le_of_mem_box (mem_sdiff.mp (block_shell (2^i) hx)).1
    exact (h x (scale i) (by unfold scale; omega)).2
  have hu := hh.trans (hs.sum_le_tsum _ (fun x _ => G_nonneg hβ x))
  rw [sum_const,card_block,nsmul_eq_mul] at hu
  push_cast at hu
  change _ ≤ chi β at hu
  rw [axial,pow_mul',scale]
  unfold scale at hu
  push_cast
  linarith only [hu]

theorem pre_exit_lower (hm : NearAxial) (hdp : SharpAxial n₀ b)
    (hIR : InfraredMajorant betaC A)
    (hc : β ∈ Set.Icc (betaC/2) betaC) (hs : Summable (G β))
    (i : ℕ) (hi : ¬ AtSharpScale β (4*scale i)) :
    hardyConstant b (initialAxis n₀) * ((2:ℝ)^i)^2 ≤
      64 * chi β * (((i : ℝ) + 1) * A) := by
  have h₁ := axial_at_scale hm hdp hc i hi
  have hβ := (half_pos critical_point_bounds.1).le.trans hc.1
  have h₂ := axial_sum_upper (hIR.lower hβ hc.2) hβ i
  have h₃ := axis_row_lower (hm β hc) hβ hs i
  rw [pow_mul'] at h₃
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (axial_nonneg _ (hm β hc) _))
  have hA := zero_le_one.trans (hIR.one_le critical_point_bounds.1.le)
  exact (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)).trans (by
    rw [mul_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity))

end
end IsingLattice
