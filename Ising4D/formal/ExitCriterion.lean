import Ising4D.formal.ExponentialDecay
import Ising4D.formal.PlusGraph

/-!
# Exit cost from any finite set at a nonsummable temperature

An ambient free volume is cut down to the set S. The first exit is an
oriented edge (u,v) with u in S and v outside. The near factor is exactly
the free two-point function in S. The use of plusBonds only enumerates
edges, introducing neither a ghost spin nor a field into that correlation.
-/

namespace IsingLattice
noncomputable section
open Finset IsingCurrent Filter
open scoped Classical

variable {S T : Finset Site} {β : ℝ}

def exitWeight (S : Finset Site) (β : ℝ) (u v : Site) : ℝ :=
  if u ∈ S ∧ v ∉ S then finiteCorr S β (pair 0 u) else 0

theorem exitWeight_nonneg (hβ : 0 ≤ β) (S : Finset Site) (u v : Site) :
    0 ≤ exitWeight S β u v := by
  unfold exitWeight
  split
  · exact finiteCorr_nonneg _ hβ _
  · exact le_rfl

def exitTotal (S : Finset Site) (β : ℝ) : ℝ :=
  ∑ e ∈ plusBonds S, (exitWeight S β e.1 e.2 + exitWeight S β e.2 e.1)

theorem exitTotal_nonneg (hβ : 0 ≤ β) (S : Finset Site) : 0 ≤ exitTotal S β :=
  sum_nonneg fun _ _ => add_nonneg (exitWeight_nonneg hβ _ _ _) (exitWeight_nonneg hβ _ _ _)

namespace Simon

def cutTerm (S : Finset Site) (β : ℝ) (y : Site) (e : Site × Site) : ℝ :=
  exitWeight S β e.1 e.2 * G β (y - e.2) + exitWeight S β e.2 e.1 * G β (y - e.1)

def cutKernel (S : Finset Site) (β : ℝ) (y : Site) : ℝ :=
  ∑ e ∈ plusBonds S, cutTerm S β y e

theorem cutTerm_nonneg (hβ : 0 ≤ β) (S : Finset Site) (y : Site) (e : Site × Site) :
    0 ≤ cutTerm S β y e :=
  add_nonneg (mul_nonneg (exitWeight_nonneg hβ _ _ _) (G_nonneg hβ _))
    (mul_nonneg (exitWeight_nonneg hβ _ _ _) (G_nonneg hβ _))

theorem exitCost_le (hβ : 0 ≤ β) (hST : S ⊆ T) (x a u v : T) (hx : x.val = 0)
    (h0 : (0 : Site) ∈ S) :
    exitCost (spinGraph T) (fun _ => β) (exterior T S) x a u v ≤
      exitWeight S β u.val v.val * G β (a.val-v.val) := by
  have h := mul_nonneg (exitWeight_nonneg hβ S u.val v.val) (G_nonneg hβ (a.val-v.val))
  unfold exitCost
  split
  · rename_i hv
    by_cases hu : u.val ∈ S
    · rw [remaining_eq hST β x u (hx.symm ▸ h0) hu, ← finiteCorr_embed_pair, hx,
        exitWeight, if_pos ⟨hu,hv⟩, mul_comm (finiteCorr T _ _)]
      exact mul_le_mul_of_nonneg_left (finiteCorr_pair_le T hβ le_rfl _ _)
        (finiteCorr_nonneg _ hβ _)
    · rw [remaining_of_deleted _ _ _ _ _ (Or.inr hu), mul_zero]
      exact h
  · exact h

theorem cut_ambient_le (hβ : 0 ≤ β) (S T : Finset Site) (y : Site) :
    (∑ e : bonds T, cutTerm S β y e.val) ≤ cutKernel S β y := by
  let R := (bonds T).filter fun e => e.1 ∈ S ∨ e.2 ∈ S
  have hR : R ⊆ plusBonds S := by
    intro e he
    obtain ⟨hb,h⟩ := mem_filter.mp he
    exact mem_plusBonds.mpr ⟨(mem_bonds.mp hb).2,h⟩
  have hzero (e) (he : e ∈ bonds T) (hn : e ∉ R) : cutTerm S β y e = 0 := by
    have hh : ¬(e.1 ∈ S ∨ e.2 ∈ S) := fun h => hn (mem_filter.mpr ⟨he,h⟩)
    simp [cutTerm, exitWeight, (not_or.mp hh).1, (not_or.mp hh).2]
  have heq := sum_subset (show R ⊆ bonds T from filter_subset _ _) hzero
  rw [sum_coe_sort, ← heq]
  exact sum_le_sum_of_subset_of_nonneg hR fun e _ _ => cutTerm_nonneg hβ S y e

theorem cut_finite_exit (hβ : 0 ≤ β) (hST : S ⊆ T)
    (h0 : (0 : Site) ∈ S) (x a : T) (hx : x.val = 0) (ha : a.val ∉ S) :
    finiteCorr T β (pair x.val a.val) ≤ Real.tanh β * cutKernel S β a.val := by
  have hn : x ∉ exterior T S := by
    change ¬ x.val ∉ S
    rw [hx]
    exact not_not.mpr h0
  have h := first_exit (spinGraph T) (fun _ => β) (exterior T S) x a (fun _ => hβ)
  rw [remaining_of_deleted _ _ _ _ _ (Or.inr ha), sub_zero, if_neg hn, zero_add, ← mul_sum] at h
  rw [finiteCorr_embed_pair]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (bond_tanh_nonneg β hβ))
  refine le_trans (sum_le_sum ?_) (cut_ambient_le hβ S T a.val)
  exact fun _ _ => add_le_add (exitCost_le hβ hST x a _ _ hx h0)
    (exitCost_le hβ hST x a _ _ hx h0)

theorem cut_simon_lieb (hβ : 0 ≤ β) (S : Finset Site) (h0 : (0 : Site) ∈ S) (y : Site) :
    G β y ≤ (if y ∈ S then 1 else 0) + Real.tanh β * cutKernel S β y := by
  split
  · have hn : 0 ≤ cutKernel S β y := sum_nonneg fun e _ => cutTerm_nonneg hβ S y e
    exact (G_le_one hβ y).trans
      (le_add_of_nonneg_right (mul_nonneg (bond_tanh_nonneg _ hβ) hn))
  · rename_i hy
    rw [zero_add]
    apply le_of_tendsto (finiteCorr_tendsto hβ (pair 0 y))
    filter_upwards [eventually_ge_atTop S, eventually_site y] with T hST ha
    exact cut_finite_exit hβ hST h0 ⟨0,hST h0⟩ ⟨y,ha⟩ rfl hy


theorem plain_row_le (hβ : 0 ≤ β) (A : Finset Site) (z v : Site) :
    (∑ x ∈ A, G β (x-z-v)) ≤ cap A β 0 := by
  simpa only [row, tilt, zero_mul, Real.exp_zero, one_mul, sub_sub] using
    row_le_cap hβ le_rfl A (z+v)

theorem cut_kernel_le (hβ : 0 ≤ β) (A S : Finset Site) (z : Site) :
    (∑ x ∈ A, cutKernel S β (x-z)) ≤ exitTotal S β * cap A β 0 := by
  unfold cutKernel exitTotal
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro e _
  unfold cutTerm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (plain_row_le hβ _ _ _) (exitWeight_nonneg hβ _ _ _))
    (mul_le_mul_of_nonneg_left (plain_row_le hβ _ _ _) (exitWeight_nonneg hβ _ _ _))

/-- Quantitative finite-volume criterion. -/
theorem cut_cap_le (hβ : 0 ≤ β) (S : Finset Site) (h0 : (0 : Site) ∈ S)
    (hc : Real.tanh β * exitTotal S β < 1) (A : Finset Site) :
    cap A β 0 ≤ S.card / (1 - Real.tanh β * exitTotal S β) := by
  have h : cap A β 0 ≤ S.card + Real.tanh β * exitTotal S β * cap A β 0 := by
    apply ciSup_le
    intro z
    let f := fun y => if y ∈ S then (1 : ℝ) else 0
    have hn (y : Site) : 0 ≤ f y := by unfold f; split <;> simp
    have hS : (∑ x ∈ A, f (x-z)) ≤ (S.card : ℝ) := by
      have h := sum_shift_le A S (-z) f hn (fun _ hy => if_neg hy)
      have he : (∑ y ∈ S, f y) = (S.card : ℝ) := by
        rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun y hy => if_pos hy)]
        simp
      simpa only [sub_eq_add_neg, he] using h
    rw [mul_assoc]
    refine le_trans ?_ (add_le_add hS
      (mul_le_mul_of_nonneg_left (cut_kernel_le hβ A S z) (bond_tanh_nonneg β hβ)))
    rw [mul_sum, ← sum_add_distrib]
    simp only [row, tilt, zero_mul, Real.exp_zero, one_mul]
    exact sum_le_sum fun x _ => cut_simon_lieb hβ S h0 (x-z)
  exact (le_div_iff₀ (sub_pos.mpr hc)).mpr (by linarith only [h])

end Simon

theorem summable_of_exit (hβ : 0 ≤ β) (S : Finset Site) (h0 : (0 : Site) ∈ S)
    (hc : Real.tanh β * exitTotal S β < 1) : Summable (G β) := by
  apply summable_of_sum_le (c := S.card / (1 - Real.tanh β * exitTotal S β)) (G_nonneg hβ)
  intro A
  have h := (Simon.row_le_cap hβ le_rfl A 0).trans (Simon.cut_cap_le hβ S h0 hc A)
  simpa [Simon.row, Simon.tilt] using h

theorem exit_criterion_tanh (hβ : 0 ≤ β) (hns : ¬ Summable (G β))
    (S : Finset Site) (h0 : (0 : Site) ∈ S) :
    1 ≤ Real.tanh β * exitTotal S β :=
  le_of_not_gt fun hc => hns (summable_of_exit hβ S h0 hc)

theorem exit_criterion (hβ : 0 ≤ β) (hns : ¬ Summable (G β))
    (S : Finset Site) (h0 : (0 : Site) ∈ S) :
    1 ≤ ∑ e ∈ plusBonds S, (exitWeight S β e.1 e.2 + exitWeight S β e.2 e.1) := by
  have h : Real.tanh β ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos _),
        Real.sinh_eq, Real.cosh_eq]
    linarith only [Real.exp_pos (-β)]
  exact (exit_criterion_tanh hβ hns S h0).trans
    (mul_le_of_le_one_left (exitTotal_nonneg hβ S) h)

end
end IsingLattice
