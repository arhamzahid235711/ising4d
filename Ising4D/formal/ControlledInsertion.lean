import Ising4D.formal.ArmRestoration
import Ising4D.formal.TerminalControl
import Ising4D.formal.Unread

/-!
# One restored insertion with verified terminal charges

The observable weight h is bounded locally by H. Its unrestricted row
has value at most F at the centre and changes by at most δ on the
relevant box. A single application therefore works for ordinary,
point, tilted and other endpoint rules, once those data are supplied.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset
open scoped Classical

variable {β γ B C F H δ : ℝ} {o : Site} {h f : Site → ℝ} {R r m M : ℕ}

/-- Cost of a near endpoint. For a point outside the box H is zero. -/
def nearCharge (C H : ℝ) (M : ℕ) : ℝ :=
  H * (C * (1 + 40 * (2 * (M : ℝ)) * (2 * (M : ℝ) + 1)))

theorem TerminalControl.near_le (t : TerminalControl γ o R h f H F δ)
    (hβ : 0 ≤ β) (hIR : InfraredMajorant β C) (hR : M ≤ R)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ β) (z : S) (hz : radiusAt S o z ≤ M) :
    nearTerminals S o M j z (fun y => h y.val) ≤ nearCharge C H M := by
  let P := univ.filter (fun y : S => radiusAt S o y ≤ M)
  have hr (y : S) (hy : y ∈ P) : spinDistance S z y ≤ 2*M := by
    have hv := (mem_filter.mp hy).2
    have hu := maxRadius_triangle z.val o y.val
    rw [maxRadius_symm o z.val] at hu
    unfold spinDistance
    unfold radiusAt at hz hv
    omega
  have hc := infrared_finite hβ hIR S z P (2*M) hr
  push_cast at hc
  apply le_trans _ (mul_le_mul_of_nonneg_left hc t.local_nonneg)
  rw [nearTerminals,mul_sum]
  unfold P
  rw [sum_filter]
  apply sum_le_sum
  intro y _
  by_cases hy : radiusAt S o y ≤ M
  · rw [if_pos hy,if_pos hy]
    exact mul_le_mul (t.local_weight y.val (hy.trans hR))
      (correlation_mono_strengths (spinGraph S) (fun _ => β) j _ hj hub)
      (correlation_nonneg _ _ _ hj) t.local_nonneg
  · rw [if_neg hy,if_neg hy,mul_zero]

/-- A is an upper bound on the sum of mark weights. Q bounds that
same sum with each weight multiplied by the corresponding short-arm
correlation. The large error for a short exit carries A, all other
costs carry Q. -/
def bandCharge (B C F H A Q : ℝ) (m M r : ℕ) : ℝ :=
  A * (hitExitFactor B C * crossingLog M / (M : ℝ)^2 * F) +
    Q * (H + windowFactor B * (144 * C * F) * ((m : ℝ)^2 * crossingLog m) /
      (1 + (r : ℝ))^2 + 2 * gapError B C m M * F)

theorem GapScale.insertionPrice_sum (g : GapScale β B C m M)
    (hF : 0 ≤ F) (hH : 0 ≤ H) {A Q : ℝ} {V : Type*}
    (P : Finset V) (w q : V → ℝ) (d : V → ℕ)
    (hw : ∀ z ∈ P, 0 ≤ w z) (hq : ∀ z ∈ P, 0 ≤ q z)
    (hr : ∀ z ∈ P, r ≤ d z)
    (hA : ∑ z ∈ P, w z ≤ A) (hQ : ∑ z ∈ P, w z * q z ≤ Q) :
    (∑ z ∈ P, w z * insertionPrice B C F H m M (d z) (q z)) ≤
      bandCharge B C F H A Q m M r := by
  have hm := zero_le_one.trans g.small.log_one
  have hM := zero_le_one.trans g.large.log_one
  have hB := windowFactor_nonneg g.tail_nonneg
  have hC := g.ir_nonneg
  have he := g.error_nonneg
  unfold bandCharge
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_right hA (by unfold hitExitFactor; positivity))
    (mul_le_mul_of_nonneg_right hQ (by positivity)))
  rw [sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  rw [mul_assoc (w z) (q z),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw z hz)
  unfold insertionPrice
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (hq z hz)
  apply add_le_add _ (le_refl _)
  apply add_le_add (le_refl _)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (add_le_add (le_refl _) (Nat.cast_le.mpr (hr z hz))) _

/-- Sum with the band weights 1/s, allowing an arbitrary nonnegative
short-arm function dominated by the full model. -/
theorem normalized_mark_bounds {V : Type*} (P : Finset V) (q u : V → ℝ)
    {s L : ℝ} (hs : 0 < s) (hsum : ∑ z ∈ P, u z = s)
    (h : ∀ z ∈ P, q z ≤ L * u z) :
    (∑ _z ∈ P, 1 / s) = (P.card : ℝ) / s ∧
      ∑ z ∈ P, 1 / s * q z ≤ L := by
  constructor
  · rw [sum_const,nsmul_eq_mul,mul_one_div]
  · rw [← mul_sum]
    have hq := sum_le_sum h
    rw [← mul_sum,hsum] at hq
    apply (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 1 / s)).trans_eq
    field_simp

/-- The sole remaining spatial sum is the full-lattice short arm at
the actual coupling γ. In particular Q can be supplied using the
relative variation bound at deterministic terminals in this band. -/
theorem TerminalControl.controlled_band (t : TerminalControl γ o R h f H F δ)
    (g : GapScale β B C m M) (hγ : 0 ≤ γ) (hγβ : γ ≤ β) (hR : M ≤ R)
    (S : Finset Site) (J L D K : bonds S → ℝ) (X Y : Set S)
    (q : ArmGraphs S o m M J L D K X Y) (hub : ∀ e, K e ≤ γ)
    (I O : bonds S → Prop) (hi : ∀ e, I e → radiusAt S o ((spinGraph S).left e) ≤ m)
    (ho : ∀ e, O e → M < radiusAt S o ((spinGraph S).left e))
    (a : S) (ha : 4 * radiusAt S o a ≤ M)
    (P : Finset S) (w : S → ℝ) (hw : ∀ z ∈ P, 0 ≤ w z) (hmr : 4*m ≤ r)
    (hl : ∀ z ∈ P, r ≤ radiusAt S o z) (hr : ∀ z ∈ P, 4 * radiusAt S o z ≤ M)
    {A Q : ℝ} (hA : ∑ z ∈ P, w z ≤ A)
    (hQ : ∑ z ∈ P, w z * G γ (z.val - a.val) ≤ Q)
    (Ψ : S → S → Counts (bonds S) → Counts (bonds S) → ℝ)
    (ht : ∀ z ∈ P, ∀ y, PairObserves I O (Ψ z y))
    {Z : ℝ} (hZ : 0 ≤ Z) (hb : ∀ z ∈ P, ∀ y n k, |Ψ z y n k| ≤ Z) :
    |(∑ z ∈ P, w z * terminalVisit (spinGraph S) D (X ∪ Y) a z
        (fun y => h y.val) (fun y _ => Ψ z y)) -
      ∑ z ∈ P, w z * splitVisit (spinGraph S) J L X Y a z
        (fun y => h y.val) (fun y _ => Ψ z y)| ≤
      4 * Z * bandCharge B C (F+δ) (nearCharge C H M) A Q m M r := by
  have hd (e) := ((q.inner e).trans (q.bound_inner e)).trans (hub e)
  have hp := add_nonneg (t.base_nonneg hγ) t.delta_nonneg
  have hrow (u : S) (hu : radiusAt S o u ≤ M) :=
    t.finite_le hγ S K (fun e => (q.nonneg e).trans ((q.inner e).trans (q.bound_inner e)))
      hub ∅ u (hu.trans hR)
  have hnear (z : S) (hz : z ∈ P) :=
    t.near_le g.top_nonneg g.infrared hR S D q.nonneg (fun e => (hd e).trans hγβ) z
      (by have := hr z hz; omega)
  have hweight : (∑ z ∈ P, w z * correlation (spinGraph S) D (pair a z)) ≤ Q := by
    apply le_trans _ hQ
    exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (spin_corr_le S D γ q.nonneg hγ hd a z) (hw z hz)
  apply (q.restored_band g (fun e => (hub e).trans hγβ) I O hi ho a ha
    (fun y => h y.val) (fun y => t.nonneg _) hp hrow P w hw
    (fun z hz => hmr.trans (hl z hz)) hr hnear Ψ ht hb).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hZ)
  have hH : 0 ≤ nearCharge C H M := by
    have := g.ir_nonneg
    have := t.local_nonneg
    unfold nearCharge
    positivity
  exact g.insertionPrice_sum hp hH P w _ _ hw
    (fun _ _ => correlation_nonneg _ _ _ q.nonneg) hl hA hweight

end
end IsingLattice
