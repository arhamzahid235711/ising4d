import Ising4D.formal.MarkComparison
import Ising4D.formal.TerminalDiscard

/-!
# Summing a price for four deterministic legs

The deterministic comparison is required only with two admissible
terminal displacements. The cost of all excluded labels is paid with
the unrestricted endpoint laws, and a common shift removes the centre
of each retained label pair.
-/

namespace IsingLattice.Charges
noncomputable section
open FreeEndpoint IsingCurrent IsingCurrent.Endpoint Finset
open scoped Classical

variable {β ξ I w₀ τ : ℝ} {R N n : ℕ} {S : Finset Site}

def LabelPrice (β p : ℝ) (S : Finset Site) (c d z x y : S) : Prop :=
  contact (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z x y ≤
    p * poleWeight β c.val d.val z.val *
      (spinLaw β (x.val-z.val) * spinLaw β (y.val-z.val))

def excludedMass (β ξ : ℝ) (R N : ℕ) (v : Site) :=
  if ¬eligible β ξ R N v then spinLaw β v else 0

theorem excludedMass_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (v : Site) :
    0 ≤ excludedMass β ξ R N v :=
  ite_nonneg (spinLaw_nonneg hβ hs _) le_rfl

theorem label_le (hβ : 0 ≤ β) (hs : Summable (G β)) (hw : 0 ≤ w₀)
    (c d z x y : S) (f : Site → ℝ) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1)
    (hl : eligible β ξ R N (x.val-z.val) → eligible β ξ R N (y.val-z.val) →
      LabelPrice β w₀ S c d z x y) :
    let P := poleWeight β c.val d.val z.val
    let u := x.val-z.val
    let v := y.val-z.val
    contact (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z x y * f (x.val-y.val) ≤
      w₀ * P * (spinLaw β u * spinLaw β v * f (x.val-y.val)) +
      P * (excludedMass β ξ R N u * spinLaw β v + spinLaw β u * excludedMass β ξ R N v) := by
  dsimp only
  have hp := pole_nonneg hβ c.val d.val z.val
  have hπ := spinLaw_nonneg hβ hs
  have he := excludedMass_nonneg (ξ := ξ) (R := R) (N := N) hβ hs
  have h := contact_at hβ hs c d z x y
  have hb := (mul_le_of_le_one_right h.1 (h1 (x.val-y.val))).trans h.2
  have hmain := mul_nonneg (mul_nonneg hw hp)
    (mul_nonneg (mul_nonneg (hπ (x.val-z.val)) (hπ (y.val-z.val))) (h0 (x.val-y.val)))
  by_cases hx : eligible β ξ R N (x.val-z.val)
  · by_cases hy : eligible β ξ R N (y.val-z.val)
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hp (add_nonneg
        (mul_nonneg (he _) (hπ _)) (mul_nonneg (hπ _) (he _))))
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hl hx hy) (h0 _)
    refine le_add_of_nonneg_of_le hmain (hb.trans (mul_le_mul_of_nonneg_left ?_ hp))
    simp [excludedMass,hx,hy]
  refine le_add_of_nonneg_of_le hmain (hb.trans (mul_le_mul_of_nonneg_left ?_ hp))
  exact le_add_of_le_of_nonneg (by simp [excludedMass,hx]) (mul_nonneg (hπ _) (he _))

theorem two_excluded (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hξ : 0 ≤ ξ) (hn : N ≤ 2^n) (S : Finset Site) (z : S) :
    ∑ x : S, ∑ y : S, (excludedMass β ξ R N (x.val-z.val) * spinLaw β (y.val-z.val) +
      spinLaw β (x.val-z.val) * excludedMass β ξ R N (y.val-z.val)) ≤
        2 * terminalCost β I ξ R N n := by
  have hA : (∑ x : S, excludedMass β ξ R N (x.val-z.val)) ≤ terminalCost β I ξ R N n :=
    terminal_at hβ hs hir hξ hn S z
  have hB : (∑ x : S, spinLaw β (x.val-z.val)) ≤ 1 :=
    translated_mass (embedSites S) (spinLaw_mass hβ hs) (spinLaw_nonneg hβ hs) z
  have hp : 0 ≤ ∑ x : S, excludedMass β ξ R N (x.val-z.val) :=
    sum_nonneg fun _ _ => excludedMass_nonneg hβ hs _
  simp only [sum_add_distrib,← mul_sum,← sum_mul]
  rw [two_mul]
  exact add_le_add ((mul_le_of_le_one_right hp hB).trans hA)
    ((mul_le_of_le_one_left hp hB).trans hA)

theorem upper_of_labels (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hξ : 0 ≤ ξ) (hn : N ≤ 2^n) (hw : 0 ≤ w₀) (ht : 0 ≤ τ)
    (c d z : S) (f : Site → ℝ) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1)
    (hl : ∀ x y : S, eligible β ξ R N (x.val-z.val) → eligible β ξ R N (y.val-z.val) →
      LabelPrice β (w₀+τ) S c d z x y) :
    UpperMark β w₀ (τ + 2*terminalCost β I ξ R N n) S c d z f := by
  have hp := pole_nonneg hβ c.val d.val z.val
  have ht' := common_shift (embedSites S) z (spinLaw_mass hβ hs) (spinLaw_nonneg hβ hs) h0 h1
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
    label_le hβ hs (add_nonneg hw ht) c d z x y f h0 h1 (hl x y)
  have h2 := two_excluded (R := R) hβ hs hir hξ hn S z
  simp only [sum_add_distrib,← mul_sum] at h h2
  have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_left ht' (mul_nonneg (add_nonneg hw ht) hp))
    (mul_le_mul_of_nonneg_left h2 hp))
  refine h'.trans ?_
  change (w₀+τ) * _ * ref β f + _ ≤ _
  linarith only [mul_le_of_le_one_right (mul_nonneg ht hp) (ref_mem hβ hs f h0 h1).2]

end
end IsingLattice.Charges
