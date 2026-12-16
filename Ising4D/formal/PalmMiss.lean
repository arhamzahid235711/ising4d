import Ising4D.formal.PalmEmbedded

/-!
# Inner detector misses in the actual weighted current pair

The pair path estimate is already terminal-weighted. In particular no
separate near-terminal probability is needed here.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

variable {β δ : ℝ} {l N : ℕ} {D S : Finset Site}

open IsingCurrent.Detector IsingCurrent.Trail

variable {θ B I K : ℝ} {L : ℕ}

theorem terminal_full_le (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) (a : S) :
    terminalRow (spinGraph S) (fun _ => β) ∅ a (fun _ => (chi β)⁻¹) ≤ 1 := by
  apply ambient_row_le hβ S (fun _ => β) (fun _ => hβ) (fun _ => le_rfl) ∅ a
    (fun _ => (chi β)⁻¹) (fun _ => inv_nonneg.mpr (chi_pos hβ hs).le)
  have ht := ((G_row_summable hs a.val).hasSum.mul_right (chi β)⁻¹)
  rwa [G_row_tsum,mul_inv_cancel₀ (chi_pos hβ hs).ne'] at ht

theorem finiteMiss_le (hβ : 0 ≤ β) (hS : box L ⊆ S)
    (a : S) (ha : a.val = 0) :
    finitePairEvent β S (globalMiss (box L) (box l)) ≤
      pairMissMass (spinGraph S) (fun _ => β) (fun _ => β) ∅ ∅ a
        (fun _ => (chi β)⁻¹) (fun _ => (chi β)⁻¹) (radiusAt S 0) L l := by
  unfold finitePairEvent pairMissMass
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  simp [terminalWeight]
  rw [← ha,padded_event_spin hβ,ha]
  apply mul_le_mul_of_nonneg_left _ (mul_self_nonneg _)
  refine pairW_mono _ _ _ _ _ (fun _ => hβ) (fun _ => hβ)
    (eventTest_bound _) (eventTest_bound _) fun n m _ _ => ?_
  have he := globalMiss_padded (l := l) hS a ha n m
  unfold eventTest
  split_ifs <;> norm_num
  tauto

theorem PathScales_miss (h : PathScales θ B I K L l) (hl : L ≤ l)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (ht : β ≤ θ) :
    (starCurrent β 0).prod (starCurrent β 0) (globalMiss (box L) (box l)) ≤
      ENNReal.ofReal (K * pathProfile L l) := by
  refine pairEvent_le hβ hs (reads_globalMiss _ _) (globalMiss_measurable _ _) ?_
  filter_upwards [eventually_site 0,eventually_ge_atTop (box L)] with S h₀ hS
  let a : S := ⟨0,h₀⟩
  have ha : radiusAt S 0 a ≤ L := by simp [radiusAt,a]
  have hp := inv_nonneg.mpr (chi_pos hβ hs).le
  apply (finiteMiss_le hβ hS a rfl).trans
  have ht' := h.two hl S 0 (fun _ => β) (fun _ => hβ) (fun _ => ht)
    a ha ∅ ∅ (fun _ => (chi β)⁻¹) (fun _ => (chi β)⁻¹) (fun _ => hp) (fun _ => hp)
    (fun z _ => terminal_full_le hβ hs S z) (fun z _ => terminal_full_le hβ hs S z)
  simpa only [one_mul] using ht'


end
end IsingLattice.Cylinder
