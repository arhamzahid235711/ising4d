import Ising4D.formal.TrailCover
import Ising4D.formal.ShortPrefix
import Ising4D.formal.AmbientRow

/-!
# Local paths to a single root in arbitrary finite lattice subgraphs

The three costs in the trail cover are bounded using the softened
short-path estimate, the translated sourceless annulus comparison
and a weighted hit bound on every possible unexplored graph. The
hypothesis on the terminal row is imposed only on the ambient graph.
-/

namespace IsingLattice

noncomputable section

open Finset IsingCurrent IsingCurrent.Trail IsingCurrent.Detector
open scoped Classical

variable {β B C F : ℝ} {M m N : ℕ}

/-- The surplus entries of this cut are immaterial to the arm event. -/
def trailCut (M m : ℕ) (h : M < m) : Cut where
  m := M
  l := m
  u := m
  v := m
  M := m
  R := m
  ml := h
  lu := le_rfl
  uv := le_rfl
  vM := le_rfl
  MR := le_rfl

/-- An arm left by the complete trail is bounded after adding
a sourceless current on the very same remaining graph. -/
theorem leftover_arm (g : GapScale β B C M m)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β) :
    observe (spinGraph S) j 0 (fun n =>
      if (Arms (spinGraph S) (radiusAt S o) (trailCut M m g.lt) n).Nonempty then 1 else 0)
      ≤ gapError B C M m := by
  let P := fun n => (Arms (spinGraph S) (radiusAt S o) (trailCut M m g.lt) n).Nonempty
  let H := fun n => if P n then (1:ℝ) else 0
  have hH (n) : |H n| ≤ 1 := by unfold H; split <;> simp
  have he := pairW_first_test (spinGraph S) j j 0 0 H hH
  rw [correlation_zero _ _ hj,mul_one] at he
  apply le_trans he.ge
  apply le_trans _ (annulus_cost g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared M m
    g.small g.large g.gap S o j j hj hub hj hub (fun _ _ => rfl))
  apply pairW_mono _ _ _ _ _ hj hj (fun n _ => hH n) (onTotal_one_bound _)
  intro n k _ _
  by_cases hp : P n
  · have h : ¬Separated (spinGraph S) (n+k) (fun z => radiusAt S o z ≤ M)
        (fun w => m ≤ radiusAt S o w) := by
      obtain ⟨x,hx,y,hy,px⟩ := hp
      exact fun h => h x hx.le ⟨y,hy.ge,(px.mono le_self_add).relax fun _ hf => hf.elim⟩
    simp [H,hp,onTotal,h]
  · rw [show H n = 0 from if_neg hp]
    unfold onTotal
    split <;> simp

/-- The possible prefix marks have total first-visit weight O(N²). -/
theorem first_window (g : GapScale β B C M m) (hN : CrossingReady β B N)
    (S : Finset Site) (o : Site) (a : S) (ha : 8 * radiusAt S o a ≤ N)
    (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β) :
    (∑ u ∈ detWindow S o N, correlation (spinGraph S) j (pair a u)) ≤
      boxFactor * (64*C) * (N : ℝ)^2 := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN.pos
  have hcard := translated_band_card S o N ((N+3)/4) (N/2) hN.pos (by omega)
  have hu (u : S) (h : u ∈ detWindow S o N) :
      correlation (spinGraph S) j (pair a u) ≤ 64*C / (N:ℝ)^2 := by
    have h₁ := (mem_filter.mp h).2.1
    have h₂ := radiusAt_change S o a u
    exact far_correlation g.top_nonneg g.infrared S j hj hub N hN.pos a u (by omega)
  have hc := g.ir_nonneg
  exact (sum_with_card _ _ hcard (by positivity) hu).trans_eq (by field_simp; ring)

def returnPrice (B C F : ℝ) (m N : ℕ) : ℝ :=
  16 * (windowFactor B * (144 * C * F) * ((m:ℝ)^2 * crossingLog m)) / (N:ℝ)^2

/-- The return may be tested after every possible prefix. Newly erased
edges do not change the hypothesis on the terminal row. -/
theorem return_price (g : GapScale β B C M m) (hN : CrossingReady β B N)
    (hm : 16*m ≤ N) (S : Finset Site) (o : Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hjk : j ≤ k) (hub : ∀ e, j e ≤ β)
    (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) (hF : 0 ≤ F)
    (hrow : ∀ z, radiusAt S o z ≤ 2*N → terminalRow (spinGraph S) k ∅ z h ≤ F)
    (u : S) (hu : u ∈ detWindow S o N) (D : Finset (bonds S)) :
    (∑ y, terminalWeight h ∅ u y * supplementedHit (spinGraph S) (reduced D j)
      (hitRegion S o m) u y) ≤ returnPrice B C F m N := by
  have hn := (mem_filter.mp hu).2.1
  have hr := reduced_le D j hj
  apply (hitbox_row g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared g.large S _ k
    (reduced_nonneg D j hj) (fun e => (hr e).trans (hjk e)) (fun e => (hr e).trans (hub e))
    o u (by omega) ∅ h hh hF (fun z hz => hrow z (by omega))).trans
  have hf := windowFactor_nonneg g.tail_nonneg
  have hc := g.ir_nonneg
  have hl := g.large.log_one
  have h₁ : (N:ℝ) ≤ 4*(1+(radiusAt S o u:ℝ)) := by
    exact_mod_cast (show N ≤ 4*(1+radiusAt S o u) by omega)
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg N) h₁ 2
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN.pos
  unfold returnPrice
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_pow] at h₂
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity :
    0 ≤ windowFactor B * (144*C*F) * ((m:ℝ)^2 * crossingLog m))).trans_eq (by ring)
def returnFactor (B C : ℝ) : ℝ := boxFactor * (64*C) * (16 * (windowFactor B * (144*C)))

/-- The parameter m is an independent intermediate radius. -/
def localPathRate (B C : ℝ) (M m N : ℕ) : ℝ :=
  shortFactor B C / (N:ℝ)^4 + gapError B C M m +
    returnFactor B C * ((m:ℝ)^2 * crossingLog m * crossingLog N / (N:ℝ)^2)

theorem localPathRate_nonneg (g : GapScale β B C M m) (hN : CrossingReady β B N) :
    0 ≤ localPathRate B C M m N := by
  have h₁ := shortFactor_nonneg g.tail_nonneg g.ir_nonneg
  have h₂ := g.error_nonneg
  have h₃ := g.large.log_one
  have h₄ := hN.log_one
  have h₅ := windowFactor_nonneg g.tail_nonneg
  have h₆ := boxFactor_pos
  have h₇ := g.ir_nonneg
  unfold localPathRate returnFactor
  positivity

theorem localPath_calculation (hN : CrossingReady β B N) (C F : ℝ) (M m : ℕ) :
    shortFactor B C * F / (N:ℝ)^4 + F * gapError B C M m +
       boxFactor * (64*C) * (N:ℝ)^2 * returnPrice B C F m N / crossingBudget N =
      F * localPathRate B C M m N := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN.pos
  have hl := zero_lt_one.trans_le hN.log_one
  unfold localPathRate returnFactor returnPrice crossingBudget
  field_simp
  ring

/-- Finite single-colour version of the local-path corollary. Neither
a support cutoff in the weights nor a lower bound for a correlation
at the terminal is needed. The row bound covers every starting point
through radius 2N in a common dominating graph k. -/
theorem detnear_single (g : GapScale β B C M m) (hN : CrossingReady β B N)
    (hm : 16*m ≤ N) (S : Finset Site) (o : Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hjk : j ≤ k) (hub : ∀ e, j e ≤ β)
    (a : S) (ha : 8 * radiusAt S o a ≤ N) (X : Set S) (h : S → ℝ)
    (hh : ∀ y, 0 ≤ h y) (hF : 0 ≤ F)
    (hrow : ∀ z, radiusAt S o z ≤ 2*N → terminalRow (spinGraph S) k ∅ z h ≤ F) :
    missMass (spinGraph S) j X a h (radiusAt S o) M N ≤ F * localPathRate B C M m N := by
  have hf := windowFactor_nonneg g.tail_nonneg
  have hc := g.ir_nonneg
  have hl := g.large.log_one
  have hprice : 0 ≤ returnPrice B C F m N := by unfold returnPrice; positivity
  have hleft (D : Finset (bonds S)) := leftover_arm g S o (reduced D j)
    (reduced_nonneg D j hj) (fun e => (reduced_le D j hj e).trans (hub e))
  have hr := (terminalRow_mono (spinGraph S) k j ∅ X a h hj hjk
    (Set.empty_subset X) hh).trans (hrow a (by omega))
  have hs := detnear_short (p := 4) g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared
    hN hN.tail S j k hj hjk hub o a ha X h hh hF hrow
  apply (miss_price (spinGraph S) j X a h (radiusAt S o) (trailCut M m g.lt)
    N (detWindow S o N) hj hh (radiusAt_height S o) (show m ≤ N by omega)
    hN.budget_pos hleft (return_price g hN hm S o j k hj hjk hub h hh hF hrow)).trans
  exact (add_le_add (add_le_add hs (mul_le_mul_of_nonneg_right hr g.error_nonneg))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (first_window g hN S o a ha j hj hub) hprice) hN.budget_pos.le)).trans_eq
    (localPath_calculation hN C F M m)

/-- Specialisation to the full susceptibility weight. β is the common
ceiling for the homogeneous spin input, γ is the current temperature.
Couplings may be reduced arbitrarily below γ. -/
theorem detnear_chi {γ : ℝ} (g : GapScale β B C M m) (hN : CrossingReady β B N)
    (hγ : 0 ≤ γ) (hgb : γ ≤ β) (hs : Summable (G γ))
    (hm : 16*m ≤ N) (S : Finset Site) (o : Site) (j : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (a : S) (ha : 8 * radiusAt S o a ≤ N) (X : Set S) :
    missMass (spinGraph S) j X a (fun _ => (chi γ)⁻¹) (radiusAt S o) M N ≤
      localPathRate B C M m N := by
  simpa only [one_mul] using detnear_single g hN hm S o j j hj le_rfl
    (fun e => (hub e).trans hgb) a ha X (fun _ => (chi γ)⁻¹)
    (fun _ => inv_nonneg.mpr (zero_le_one.trans (chi_ge_one hγ hs))) zero_le_one
    (fun z _ => chi_row_le hγ hs S j hj hub ∅ z)

end
end IsingLattice
