import Ising4D.formal.ExitCriterion
import Ising4D.formal.WiredSubgraph

/-!
# Summability forces vanishing plus magnetisation

An exit to the single ghost leaves exactly the finite free graph on
the near side. On a box each near endpoint lies on the inner shell
and appears at most eight times. The spin sum over this shell vanishes
at summable temperatures. Antitonicity then removes the box restriction.
-/

namespace IsingLattice

noncomputable section

open CurrentSwitch IsingCurrent Filter Finset
open scoped Topology Classical

variable {β : ℝ}

theorem plusBonds_sum_le (S D : Finset Site) (f : Site → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hs : ∀ x ∉ D, f x = 0) :
    (∑ e ∈ plusBonds S, (f e.1 + f e.2)) ≤ 8 * ∑ x ∈ D, f x := by
  let T := box (S.sup l1 + 1)
  have hst : plusBonds S ⊆ bonds T := filter_subset _ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg hst
    (fun e _ _ => add_nonneg (hn e.1) (hn e.2))) ?_
  rw [← sum_coe_sort (bonds T), sum_bonds T (fun u v => f u + f v), sum_comm]
  calc
    _ ≤ ∑ _i : Fin 4, ((∑ x ∈ D, f x) + ∑ x ∈ D, f x) := by
      refine sum_le_sum fun i _ => ?_
      calc
        _ ≤ ∑ u ∈ T, (f (u+0) + f (u+step i)) := by
          refine sum_le_sum fun u _ => ?_
          split
          · simp only [add_zero, le_refl]
          · exact add_nonneg (hn _) (hn _)
        _ ≤ _ := by
          rw [sum_add_distrib]
          exact add_le_add (Simon.sum_shift_le _ _ _ _ hn hs) (Simon.sum_shift_le _ _ _ _ hn hs)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring

namespace Simon

theorem exitWeight_le_charge (hβ : 0 ≤ β) (r : ℕ) (u v : Site) (he : l1 (v-u) = 1) :
    Real.tanh β * exitWeight (box (r+1)) β u v ≤ charge β r u := by
  unfold exitWeight
  split
  · rename_i h
    have hu : u ∈ shell r := mem_sdiff.mpr ⟨h.1, fun hi => h.2 (neighbour_mem hi he)⟩
    exact le_of_eq (if_pos hu).symm
  · rw [mul_zero]
    exact charge_nonneg hβ _ _

theorem exitTotal_box_le (hβ : 0 ≤ β) (r : ℕ) :
    Real.tanh β * exitTotal (box (r+1)) β ≤ exitMass β r := by
  rw [exitTotal, mul_sum]
  refine le_trans (sum_le_sum ?_) (plusBonds_sum_le (box (r+1)) (shell r) (charge β r)
    (charge_nonneg hβ r) (fun u hu => if_neg hu))
  intro e he
  have h : l1 (e.2-e.1) = 1 := (nearest _ _).mpr (Or.inl (mem_plusBonds.mp he).1)
  have h' : l1 (e.1-e.2) = 1 := by rw [← neg_sub,l1_neg,h]
  rw [mul_add]
  exact add_le_add (exitWeight_le_charge hβ r _ _ h) (exitWeight_le_charge hβ r _ _ h')

theorem exitMass_tendsto_zero (hβ : 0 ≤ β) (hs : Summable (G β)) :
    Tendsto (exitMass β) atTop (𝓝 0) := by
  have hb : Tendsto (fun r => ∑ x ∈ box r, G β x) atTop (𝓝 (chi β)) :=
    hs.hasSum.comp tendsto_box
  have hd := (hb.comp (tendsto_add_atTop_nat 1)).sub hb
  have ht : Tendsto (fun r => 8 * (Real.tanh β *
      ((∑ x ∈ box (r+1), G β x) - (∑ x ∈ box r, G β x)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, mul_zero] using
      (hd.const_mul (Real.tanh β)).const_mul 8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro r
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
      (sum_nonneg fun u _ => charge_nonneg hβ r u)
  · intro r
    have hdiff : (∑ x ∈ box (r+1), G β x) - (∑ x ∈ box r, G β x) =
        ∑ x ∈ shell r, G β x :=
      (eq_sub_of_add_eq (sum_sdiff (f := G β) (box_mono (Nat.le_succ r)))).symm
    dsimp only
    rw [hdiff, mul_sum (s := shell r) (a := Real.tanh β)]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => charge_le hβ r u) (by norm_num)


end Simon

theorem wired_exit_eq (S : Finset Site) (hβ : 0 ≤ β) (h0 : (0 : Site) ∈ S) (u v : Site) :
    exitCost (wired S) (fun _ => β) (exterior S S) (clip S 0) none (clip S u) (clip S v) =
      exitWeight S β u v := by
  have hs : S ⊆ S := Subset.rfl
  rw [exitCost, clip_mem_exterior hs, exitWeight]
  by_cases hv : v ∈ S
  · simp [hv]
  rw [if_pos hv, clip_out hv, pair_self, correlation_zero _ _ (fun _ => hβ), one_mul]
  by_cases hu : u ∈ S
  · rw [if_pos ⟨hu,hv⟩]
    exact wired_remaining S S hs β 0 u h0 hu
  · rw [if_neg (fun h => hu h.1)]
    exact remaining_of_deleted _ _ _ _ _ (Or.inr ((clip_mem_exterior hs u).mpr hu))

/-- The finite-volume upper bound involves only free correlations in S. -/
theorem plusMag_le_exitTotal (S : Finset Site) (hβ : 0 ≤ β) (h0 : (0 : Site) ∈ S) :
    plusMag S β ≤ Real.tanh β * exitTotal S β := by
  have hx : clip S 0 ∉ exterior S S := fun h =>
    (clip_mem_exterior (show S ⊆ S from Subset.rfl) 0).mp h h0
  have ht := first_exit (wired S) (fun _ => β) (exterior S S) (clip S 0) none (fun _ => hβ)
  rw [remaining_of_deleted _ _ _ _ _ (Or.inr (none_mem_exterior S S)),
    sub_zero, if_neg hx, zero_add] at ht
  rw [plusMag_eq, ghostMag, exitTotal, ← sum_coe_sort (plusBonds S), mul_sum]
  refine ht.trans_eq (sum_congr rfl fun e _ => ?_)
  exact congrArg (Real.tanh β * ·) (congrArg₂ (· + ·)
    (wired_exit_eq S hβ h0 e.val.1 e.val.2) (wired_exit_eq S hβ h0 e.val.2 e.val.1))

theorem plusMag_box_le (hβ : 0 ≤ β) (r : ℕ) :
    plusMag (box (r+1)) β ≤ Simon.exitMass β r :=
  (plusMag_le_exitTotal _ hβ (zero_mem_box _)).trans (Simon.exitTotal_box_le hβ r)

/-- Vanishing along the full directed system of free interiors with
plus exterior spins. The summability hypothesis refers to the distinct
infinite-volume free two-point function. -/
theorem plusMag_tendsto_zero (hβ : 0 ≤ β) (hs : Summable (G β)) :
    Tendsto (fun S => plusMag S β) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun S =>
    ha.trans_le (plusMag_nonneg S hβ), ?_⟩
  intro c hc
  obtain ⟨r,hr⟩ := ((Simon.exitMass_tendsto_zero hβ hs).eventually_lt_const hc).exists
  filter_upwards [eventually_ge_atTop (box (r+1))] with S hS
  exact lt_of_le_of_lt ((plusMag_antitone hβ hS).trans (plusMag_box_le hβ r)) hr

end
end IsingLattice
