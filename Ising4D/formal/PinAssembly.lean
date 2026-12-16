import Ising4D.formal.PinPrice
import Ising4D.formal.MarkLimit

/-!
# From the four-pin upper price to the marked cancellation

For fixed cutoffs there are only finitely many possible retained
marks. Consequently convergence of the double-star price suffices,
with no rate in the increasing free domain.
-/

namespace IsingLattice.Charges
noncomputable section
open FreeEndpoint Finset Filter

variable {β ξ I p p' τ α γ θ η : ℝ} {R P N n l r : ℕ} {c d : Site}
  {f : Site → ℝ}

def UniformLabels (β ξ τ : ℝ) (c d : Site) (R N l r : ℕ) : Prop :=
  ∀ᶠ S : Finset Site in atTop, ∀ a b : S, a.val = c → b.val = d →
    ∀ z : S, admissible β ξ c d R N z.val →
    ∀ x y : S, eligible β ξ R N (x.val-z.val) → eligible β ξ R N (y.val-z.val) →
      LabelPrice β (markPrice β S z l r+τ) S a b z x y

theorem LabelPrice.mono {S : Finset Site} {a b z x y : S}
    (h : LabelPrice β p S a b z x y) (hβ : 0 ≤ β) (hs : Summable (G β)) (hp : p ≤ p') :
    LabelPrice β p' S a b z x y :=
  le_trans h (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (pole_nonneg hβ _ _ _))
    (mul_nonneg (spinLaw_nonneg hβ hs _) (spinLaw_nonneg hβ hs _)))

theorem admissible.in_box {z : Site} (h : admissible β ξ c d R N z) :
    z ∈ box (maxRadius c + N) := by
  have hm := maxRadius_triangle 0 c z
  rw [sub_zero,sub_zero,maxRadius_symm z c] at hm
  exact maxRadius_le.mp (hm.trans (Nat.add_le_add_left
    (maxRadius_le.mpr (mem_sdiff.mp h.1.1).1) _))

theorem markMean_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (l r : ℕ) :
    0 ≤ w β l r :=
  priceMean_nonneg hβ (fun F => (U_bounds hβ hs l F).1) r

def pinCost (β I ξ τ : ℝ) (R N n : ℕ) :=
  τ + 2*terminalCost β I ξ R N n

theorem pinCost_nonneg (hβ : 0 ≤ β) (hs : Summable (G β))
    (hir : InfraredMajorant β I) (hξ : 0 ≤ ξ) (hn : N ≤ 2^n) (ht : 0 ≤ τ) :
    0 ≤ pinCost β I ξ τ R N n := by
  have h := terminal_discard (R := R) hβ hs hir hξ hn ∅ (by simp)
  rw [sum_empty] at h
  unfold pinCost
  positivity

theorem UniformLabels.upper (h : UniformLabels β ξ τ c d R N l r)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hξ : 0 ≤ ξ) (hn : N ≤ 2^n) (ht : 0 ≤ τ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    UniformUpper β ξ (w β l r) (pinCost β I ξ τ R N n) c d R N f := by
  intro u hu
  filter_upwards [h,markPrice_eventually hβ hs l r (box (maxRadius c+N)) hu]
    with S hS hp a b ha hb z hz
  have hw := markMean_nonneg hβ hs l r
  rw [pinCost,show τ + 2*terminalCost β I ξ R N n + u =
    (τ+u) + 2*terminalCost β I ξ R N n by ring]
  refine upper_of_labels hβ hs hir hξ hn hw (add_nonneg ht hu.le) a b z f h0 h1 ?_
  exact fun x y hx hy => (hS a b ha hb z hz x y hx hy).mono hβ hs
    (by linarith only [(abs_le.mp (hp z hz.in_box)).2])

theorem UniformLabels.marked (h : UniformLabels β ξ τ c d R N l r)
    (hr : MarkRegion ξ c d R P N n)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (ht : 0 ≤ τ) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hc : MarkCosts β I ξ (w β l r) (pinCost β I ξ τ R N n) α γ θ η R P N n r)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hl : UniformLower β ξ (w β l r) α γ c d R N r) :
    MarkedAt β c d f θ η :=
  hr.marked hβ hs hir (markMean_nonneg hβ hs l r)
    (pinCost_nonneg hβ hs hir hr.threshold hr.cover ht) ha hg hc h0 h1
    (h.upper hβ hs hir hr.threshold hr.cover ht h0 h1)
    (h.upper hβ hs hir hr.threshold hr.cover ht (fun x => sub_nonneg.mpr (h1 x))
      (fun x => sub_le_self _ (h0 x))) hl

end
end IsingLattice.Charges
