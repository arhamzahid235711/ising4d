import Ising4D.formal.HitBudget
import Ising4D.formal.MarkTotals
import Ising4D.formal.LossWeight
import Ising4D.formal.PriceMoment

/-!
# Geometry of the retained hit square

Use the full spin bubble outside radius R in the leaf. The other
pole need not be separated from this leaf's origin. The exclusion
cost and the false exterior detections decay by bare powers of the
intermediate radii.
-/

namespace IsingLattice.Charges

open IsingCurrent CurrentSwitch Price HitProduct HitSquare HitDetector Detector
open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {S : Finset Site} {β ξ I ε C : ℝ} {m P d D R N n : ℕ} {o x z : Site}

def closeBudget (I : ℝ) (D R : ℕ) := 81 * (D:ℝ)^4 * (4*I/(R:ℝ)^2)

def falseBudget (I : ℝ) (d D : ℕ) := 81 * (d:ℝ)^4 * (80*(D:ℝ)^3 * (4*I/(D:ℝ)^2)^2)

theorem small_box {P : Finset S} (o : Site) (hD : 0 < D)
    (hp : ∀ z ∈ P, maxRadius (z.val-o) ≤ D) : (P.card:ℝ) ≤ 81 * (D:ℝ)^4 := by
  have hm : 2*D+1 ≤ 3*D := by omega
  have h := (card_in_box P o D hp).trans (Nat.pow_le_pow_left hm 4)
  have h' : (P.card:ℝ) ≤ (3*(D:ℝ))^4 := by exact_mod_cast h
  exact h'.trans_eq (by ring)

theorem shifted_sphere (S : Finset Site) (o : Site) (hD : 0 < D) :
    ((univ.filter fun z : S => radiusAt S o z = D).card:ℝ) ≤ 80 * (D:ℝ)^3 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  let f : S ↪ Site := ⟨fun z => z.val-o, fun _ _ h => Subtype.ext (sub_left_injective h)⟩
  let T := univ.filter fun z : S => radiusAt S o z = j+1
  have ht : T.map f ⊆ box (j+1) \ box j := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    have hr : maxRadius (f z) = j+1 := (mem_filter.mp hz).2
    exact mem_sdiff.mpr ⟨maxRadius_le.mp hr.le,fun h => by
      have := maxRadius_le.mpr h; omega⟩
  rw [Nat.cast_succ]
  refine le_trans ?_ (box_shell_card j)
  have ht' := card_le_card ht
  rw [card_map] at ht'
  exact_mod_cast ht'

theorem distant_spin (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (hR : 0 < R)
    (hx : R ≤ 2*maxRadius x) : G β x ≤ 4*I/(R:ℝ)^2 := by
  rw [le_div_iff₀ (by positivity)]
  have h₁ : (R:ℝ) ≤ 2*(maxRadius x:ℝ) := by exact_mod_cast hx
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) R)
    (h₁.trans (show 2*(maxRadius x:ℝ) ≤ 2*(1+(maxRadius x:ℝ)) by linarith)) 2
  exact (mul_le_mul_of_nonneg_left h₂ (G_nonneg hβ x)).trans
    (by linarith only [hir x])

theorem close_bound (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (hD : 0 < D)
    (hR : 2*D ≤ R) (a v : S) (hv : v.val-a.val ∉ box R) :
    (∑ y : S with radiusAt S v.val y < D, G β (y.val-a.val)) ≤ closeBudget I D R := by
  have h₁ : R < maxRadius (v.val-a.val) := lt_of_not_ge fun h => hv (maxRadius_le.mp h)
  have hI := zero_le_one.trans (hir.one_le hβ)
  let T := univ.filter fun y : S => radiusAt S v.val y < D
  calc
    _ ≤ ∑ _y ∈ T, 4*I/(R:ℝ)^2 := by
      refine sum_le_sum fun y hy => distant_spin hβ hir (by omega) ?_
      have h₂ : maxRadius (y.val-v.val) < D := (mem_filter.mp hy).2
      have h₃ := maxRadius_triangle a.val y.val v.val
      rw [maxRadius_symm v.val y.val] at h₃
      omega
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (small_box v.val hD
        (fun z hz => (show radiusAt S v.val z < D from (mem_filter.mp hz).2).le)) (by positivity)

theorem false_bound (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (hd : 0 < d)
    (hD : 2*d ≤ D) (v : S) :
    sphereCost (spinGraph S) (radiusAt S v.val) (fun _ => β) d D ≤ falseBudget I d D := by
  have hD' : 0 < D := by omega
  have hI := zero_le_one.trans (hir.one_le hβ)
  let U := univ.filter fun y : S => radiusAt S v.val y = d
  let W := univ.filter fun y : S => radiusAt S v.val y = D
  calc
    _ ≤ ∑ _x ∈ U, ∑ _y ∈ W, (4*I/(D:ℝ)^2)^2 := by
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => pow_le_pow_left₀
        (correlation_nonneg _ _ _ (fun _ => hβ))
        ((spin_corr_le S _ β (fun _ => hβ) hβ (fun _ => le_rfl) x y).trans
          (distant_spin hβ hir hD' ?_)) 2
      have h₁ : maxRadius (x.val-v.val) = d := (mem_filter.mp hx).2
      have h₂ : maxRadius (y.val-v.val) = D := (mem_filter.mp hy).2
      have h₃ := maxRadius_triangle v.val x.val y.val
      omega
    _ ≤ _ := by
      have hU : (U.card:ℝ) ≤ 81 * (d:ℝ)^4 :=
        small_box v.val hd (fun z hz => (show radiusAt S v.val z = d from
          (mem_filter.mp hz).2).le)
      have hW : (W.card:ℝ) ≤ 80 * (D:ℝ)^3 := shifted_sphere S v.val hD'
      simp only [sum_const,nsmul_eq_mul,falseBudget]
      gcongr

def branchBudget (β I : ℝ) (R : ℕ) := exteriorSq β R + nearBudget I R R

theorem exteriorSq_pos (hβ : 0 ≤ β) (hs : Summable (G β)) (R : ℕ) :
    0 ≤ exteriorSq β R := by
  have h := sum_retained (R := R) (N := R) (c := 0) (d := 0) (ξ := 0) hβ hs ∅
  simpa using h

theorem branchBudget_pos (hβ : 0 ≤ β) (hs : Summable (G β))
    (hir : InfraredMajorant β I) (R : ℕ) : 0 ≤ branchBudget β I R := by
  have hI := zero_le_one.trans (hir.one_le hβ)
  exact add_nonneg (exteriorSq_pos hβ hs R) (by unfold nearBudget; positivity)

theorem leaf_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hR : 0 < R) (hC : 0 ≤ C) (c a v : S) (ξ : ℝ) (N : ℕ) :
    leaf (spinGraph S) (fun _ => β) (fun y =>
      HitProduct.markWeight (admissible β ξ c.val a.val R N y.val) (G β (y.val-a.val)) C) v ≤
      C * branchBudget β I R := by
  let B (z) := admissible β ξ c.val a.val R N z
  calc
    _ ≤ ∑ y : S, if B y.val then C * poleWeight β a.val v.val y.val else 0 := by
      refine sum_le_sum fun y _ => ?_
      dsimp only [B,HitProduct.markWeight]
      split
      · have h₁ := spin_corr_le S (fun _ => β) β (fun _ => hβ) hβ (fun _ => le_rfl) v y
        refine (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (G_nonneg hβ _) hC)).trans_eq ?_
        unfold poleWeight
        ring
      · rw [zero_mul]
    _ ≤ _ := by
      rw [mark_filter S B (fun y => C * poleWeight β a.val v.val y),← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_one_far hβ hs hir hR v.val _
        (fun y hy => (show admissible β ξ c.val a.val R N y from (mem_filter.mp hy).2).far.2)) hC

end
end IsingLattice.Charges
