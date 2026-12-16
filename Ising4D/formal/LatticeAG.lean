import Ising4D.formal.AGLimit
import Ising4D.formal.EdgeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The infinite-volume Aizenman–Graham bound

The only analytic assumption on the actual lattice two-point function
is summability at the chosen nonnegative β. Each finite endpoint sum is
dominated by the squared susceptibility. After anchoring a bond at its
far endpoint v, the remaining majorant is the squared susceptibility
times G(v)^2. This gives the exact factor of eight without a boundary
correction or a monotonicity assertion for the disconnection mass.
-/

namespace IsingLattice

noncomputable section

open CurrentSwitch IsingCurrent Endpoint Finset Filter
open scoped Topology

namespace AG

variable {β : ℝ}

/-- The sum over source-pair endpoints, weighted at the far endpoint of
a bond of displacement d. -/
def term (β : ℝ) (S : Finset Site) (d v : Site) : ℝ :=
  G β v ^ 2 * mass β S (v-d) v

def row (β : ℝ) (S : Finset Site) (d : Site) : ℝ := ∑' v, term β S d v

theorem term_nonneg (hβ : 0 ≤ β) (S : Finset Site) (d v : Site) :
    0 ≤ term β S d v :=
  mul_nonneg (sq_nonneg _) (mass_nonneg hβ _ _ _)

theorem term_le (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) (d v : Site) :
    term β S d v ≤ G β v ^ 2 * chi β ^ 2 :=
  mul_le_mul_of_nonneg_left (mass_le hβ hs S _ _) (sq_nonneg _)

theorem term_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) (d : Site) :
    Summable (term β S d) :=
  Summable.of_nonneg_of_le (term_nonneg hβ S d) (term_le hβ hs S d)
    ((G_sq_summable hβ hs).mul_right _)

theorem row_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (d : Site) :
    Tendsto (fun S => row β S d) atTop
      (𝓝 (infiniteBubble β * testMass (J β) (fun _ => 1) d)) := by
  rw [infiniteBubble, ← tsum_mul_right]
  refine tendsto_tsum_of_dominated_convergence (f := fun S => term β S d)
    ((G_sq_summable hβ hs).mul_right (chi β ^ 2)) ?_ ?_
  · intro v
    have ht := mass_tendsto hβ hs (v-d) v
    rw [sub_sub_cancel] at ht
    exact ht.const_mul (G β v ^ 2)
  · refine Eventually.of_forall fun S v => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg hβ S d v)]
    exact term_le hβ hs S d v

theorem directions_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) :
    Tendsto (fun S => directions (row β S)) atTop
      (𝓝 (infiniteBubble β * directions (testMass (J β) (fun _ => 1)))) := by
  unfold directions
  rw [mul_sum]
  refine tendsto_finset_sum _ fun i _ => ?_
  rw [mul_add]
  exact (row_tendsto hβ hs _).add (row_tendsto hβ hs _)

/-- Extend both orientation sums to the whole lattice. In the forward
term the basepoint is translated by d. The reverse term is already
anchored at its far endpoint. -/
theorem row_pair_le (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) (d : Site) :
    (∑ a ∈ S, if a+d ∈ S then
      G β (a+d)^2 * mass β S a (a+d) + G β a ^ 2 * mass β S (a+d) a else 0) ≤
    row β S d + row β S (-d) := by
  have ht := term_summable hβ hs S d
  have hp := (Equiv.addRight d).summable_iff.mpr ht
  calc
    _ ≤ ∑ a ∈ S, (term β S d (a+d) + term β S (-d) a) := by
      refine sum_le_sum fun a _ => ?_
      split
      · simp [term]
      · exact add_nonneg (term_nonneg hβ _ _ _) (term_nonneg hβ _ _ _)
    _ = (∑ a ∈ S, term β S d (a+d)) + ∑ a ∈ S, term β S (-d) a := sum_add_distrib
    _ ≤ _ := by
      apply add_le_add
      · refine (hp.sum_le_tsum S (fun _ _ => term_nonneg hβ _ _ _)).trans_eq ?_
        exact (Equiv.addRight d).tsum_eq _
      · exact (term_summable hβ hs S (-d)).sum_le_tsum S (fun _ _ => term_nonneg hβ _ _ _)

theorem oriented_le (hβ : 0 ≤ β) (S : Finset Site) (h0 : (0 : Site) ∈ S) (u v : S) :
    agOriented (spinGraph S) (fun _ => β) ⟨0,h0⟩ u v ≤
      G β v ^ 2 * mass β S u v := by
  rw [agOriented, ← mass_in hβ, ← finiteCorr_embed_pair]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (finiteCorr_nonneg S hβ _) (finiteCorr_le S hβ _) 2)
    (mass_nonneg hβ _ _ _)

theorem edges_le (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) (h0 : (0 : Site) ∈ S) :
    (∑ e : bonds S, Real.tanh β *
      (agOriented (spinGraph S) (fun _ => β) ⟨0,h0⟩ ((spinGraph S).left e) ((spinGraph S).right e) +
       agOriented (spinGraph S) (fun _ => β) ⟨0,h0⟩ ((spinGraph S).right e) ((spinGraph S).left e))) ≤
    Real.tanh β * directions (row β S) := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (bond_tanh_nonneg _ hβ)
  let f := fun u v => G β v ^ 2 * mass β S u v + G β u ^ 2 * mass β S v u
  calc
    _ ≤ ∑ e : bonds S, f e.val.1 e.val.2 := by
      refine sum_le_sum fun e _ => ?_
      exact add_le_add (oriented_le hβ S h0 _ _) (oriented_le hβ S h0 _ _)
    _ ≤ _ := by
      rw [sum_bonds S f, sum_comm]
      exact sum_le_sum fun i _ => row_pair_le hβ hs S (step i)

theorem finite_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site)
    (h0 : (0 : Site) ∈ S) :
    rooted β S ^ 2 ≤ infiniteBubble β * chi β + Real.tanh β * directions (row β S) := by
  rw [rooted_eq S h0]
  refine (ag_summed_le (spinGraph S) (fun _ => β) ⟨0,h0⟩ (chi β) (fun _ => hβ)
    (row_le hβ hs S)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (bubble_le hβ hs S h0) (chi_pos hβ hs).le)
    (edges_le hβ hs S h0)

theorem limit_bound (hβ : 0 ≤ β) (hs : Summable (G β)) :
    chi β ^ 2 ≤ infiniteBubble β * chi β + Real.tanh β *
      (infiniteBubble β * directions (testMass (J β) (fun _ => 1))) := by
  refine le_of_tendsto_of_tendsto ((rooted_tendsto hβ hs).pow 2)
    (((directions_tendsto hβ hs).const_mul (Real.tanh β)).const_add _) ?_
  filter_upwards [eventually_site 0] with S h0
  exact finite_bound hβ hs S h0

theorem odd_step_le (hβ : 0 ≤ β) (n : ℕ) : edgeOdd β (n+1) ≤ β * edgeEven β n := by
  unfold edgeOdd edgeEven
  by_cases hn : (n : Fin 2) = 0
  · have hn' : ((n+1 : ℕ) : Fin 2) ≠ 0 := by simp [hn]
    rw [if_pos hn', if_pos hn, ← mul_div_assoc, pow_succ']
    exact div_le_div_of_nonneg_left (mul_nonneg hβ (pow_nonneg hβ _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ _)))
  · have h1 : (n : Fin 2) = 1 := (show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ hn
    have hn' : ((n+1 : ℕ) : Fin 2) = 0 := by rw [Nat.cast_add, Nat.cast_one, h1, bit_twice]
    rw [if_neg (not_not.mpr hn'), if_neg hn, mul_zero]

theorem tanh_le (hβ : 0 ≤ β) : Real.tanh β ≤ β := by
  have ho := edge_odd_sum β
  have he := edge_even_sum β
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos β),
    ← ho.tsum_eq, ho.summable.tsum_eq_zero_add, show edgeOdd β 0 = 0 by simp [edgeOdd],
    zero_add, ← he.tsum_eq, ← tsum_mul_left]
  exact (ho.summable.comp_injective Nat.succ_injective).tsum_le_tsum
    (odd_step_le hβ) (he.summable.mul_left β)

end AG

/-- Eq. (ag-bound) for the free nearest-neighbour lattice. The first
bound retains the exact hyperbolic tangent. -/
theorem ag_bound {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) :
    1 ≤ infiniteBubble β / chi β + 8 * Real.tanh β * infiniteBubble β * q β ∧
    infiniteBubble β / chi β + 8 * Real.tanh β * infiniteBubble β * q β ≤
      infiniteBubble β / chi β + 8 * β * infiniteBubble β * q β := by
  have hc := chi_pos hβ hs
  have hb : 0 ≤ infiniteBubble β := tsum_nonneg fun _ => sq_nonneg _
  constructor
  · have h := AG.limit_bound hβ hs
    have hq : directions (testMass (J β) (fun _ => 1)) = 8 * chi β ^ 2 * q β :=
      (endpoint_den_mul hβ hs (fun _ => 1)).symm
    rw [hq] at h
    have hc2 := sq_pos_of_pos hc
    calc
      1 = chi β ^ 2 / chi β ^ 2 := (div_self hc2.ne').symm
      _ ≤ _ := div_le_div_of_nonneg_right h hc2.le
      _ = _ := by
        field_simp [hc.ne']
        ring
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (AG.tanh_le hβ) (by norm_num)) hb)
      (q_nonneg hβ))

end
end IsingLattice
