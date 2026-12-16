import Ising4D.formal.PalmExterior
import Ising4D.formal.ReadPaths

/-!
# Weighted limits of joint events read on explored components

The finite volume expands over all finite vertex sets. At each fixed
summable temperature the dominating terminal table is G(x) G(y).
Exploration may use several components of the two currents.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

variable {β δ : ℝ} {l N : ℕ} {D S : Finset Site}

open MeasureTheory
variable {U : Set CurrentPair}

theorem window_join_iff (B : Finset Site) (T : Counts Edge) (a z : Site) :
    joinedWindow B T a z ↔ Joins latticeGraph T (fun e => e ∉ window B) a z := by
  constructor
  · intro h W hw
    exact h W fun e he _ => hw e.val he (not_not.mpr e.property)
  · intro h W hw
    exact h W fun e he hi => hw ⟨e,not_not.mp hi⟩ he (by simp)

theorem reads_globalMiss (A B : Finset Site) :
    ReadsComponents {0} (globalMiss A B) := by
  intro p q h
  have h₀ : (0 : Site) ∈ ({0} : Finset Site) := mem_singleton_self _
  unfold globalMiss
  simp only [Set.mem_setOf_eq,window_join_iff,IsingCurrent.Joined,h.sum h₀]

theorem reads_globalExtra (C R : Finset Site) :
    ReadsComponents (insert 0 R) (globalExtra C R) := by
  intro p q h
  have h₀ : (0 : Site) ∈ insert 0 R := mem_insert_self _ _
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  have hz' : z ∈ insert 0 R := mem_insert_of_mem hz
  exact and_congr (not_congr (h.sum h₀ _ z))
    (exists_congr fun w => and_congr Iff.rfl (h.sum hz' _ w))

def finitePairEvent (β : ℝ) (S : Finset Site) (U : Set CurrentPair) : ℝ :=
  ∑ x : S, ∑ y : S, (chi β)⁻¹ * (chi β)⁻¹ *
    (padded β (pair 0 x.val) (pair 0 y.val) S).real U

theorem padded_event_le (hβ : 0 ≤ β) (S : Finset Site) (x y : Site) (U : Set CurrentPair) :
    (padded β (pair 0 x) (pair 0 y) S).real U ≤ G β x * G β y := by
  letI := padded_finite hβ (pair 0 x) (pair 0 y) S
  apply le_trans (measureReal_mono (Set.subset_univ U))
  rw [measureReal_def,padded_total hβ,ENNReal.toReal_ofReal
    (mul_nonneg (finiteCorr_nonneg S hβ _) (finiteCorr_nonneg S hβ _))]
  exact mul_le_mul (finiteCorr_le S hβ _) (finiteCorr_le S hβ _)
    (finiteCorr_nonneg S hβ _) (G_nonneg hβ x)

theorem pairEvent_limit (hβ : 0 ≤ β) (hs : Summable (G β)) {R : Finset Site}
    (hu : ReadsComponents R U) (hm : MeasurableSet U) :
    Tendsto (fun S => finitePairEvent β S U) atTop
      (𝓝 (((starCurrent β 0).prod (starCurrent β 0)).real U)) := by
  let f (S : Finset Site) (p : Site × Site) :=
    if p ∈ S ×ˢ S then (padded β (pair 0 p.1) (pair 0 p.2) S).real U else 0
  let g (p : Site × Site) :=
    ((measure β (pair 0 p.1)).prod (measure β (pair 0 p.2))).real U
  have ht (p : Site × Site) : Tendsto (fun S => f S p) atTop (𝓝 (g p)) := by
    refine (component_tendsto hβ hs (supported_pair 0 p.1) (pair 0 p.2) hu).congr' ?_
    filter_upwards [eventually_site p.1,eventually_site p.2] with S hx hy
    exact (if_pos (mem_product.mpr ⟨hx,hy⟩)).symm
  have hb (S : Finset Site) (p : Site × Site) : ‖f S p‖ ≤ G β p.1 * G β p.2 := by
    unfold f
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact padded_event_le hβ S _ _ _
    · rw [norm_zero]
      exact mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _)
  have hsum : Summable (fun p : Site × Site => G β p.1 * G β p.2) := by
    simpa only [sub_zero] using AG.mass_majorant hs 0 0
  have hgs : Summable g := Summable.of_norm_bounded _ hsum fun p =>
    le_of_tendsto (ht p).norm (Eventually.of_forall (fun S => hb S p))
  have eg : ENNReal.ofReal ((∑' p, g p)/(chi β)^2) =
      (starCurrent β 0).prod (starCurrent β 0) U := by
    rw [star_pair_apply hβ hs _ _ U hm,ENNReal.ofReal_div_of_pos (sq_pos_of_pos (chi_pos hβ hs)),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hgs]
    exact congrArg (· / _) (tsum_congr fun p => ENNReal.ofReal_toReal (measure_ne_top _ U))
  rw [measureReal_def,← eg,ENNReal.toReal_ofReal
    (div_nonneg (tsum_nonneg fun _ => measureReal_nonneg) (sq_nonneg _))]
  have hlim := tendsto_tsum_of_dominated_convergence (f := f) hsum ht (Eventually.of_forall hb)
  refine (hlim.div_const _).congr fun S => ?_
  rw [tsum_eq_sum (s := S ×ˢ S) (fun p hp => if_neg hp),div_eq_mul_inv,
    mul_comm,← inv_pow,sq,mul_sum,sum_product,← sum_attach S]
  unfold finitePairEvent
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_attach S]
  exact sum_congr rfl fun y _ => congrArg (_ * ·) (if_pos (mem_product.mpr ⟨x.property,y.property⟩))

theorem pairEvent_le (hβ : 0 ≤ β) (hs : Summable (G β)) {R : Finset Site}
    (hu : ReadsComponents R U) (hm : MeasurableSet U)
    (he : ∀ᶠ S in atTop, finitePairEvent β S U ≤ δ) :
    (starCurrent β 0).prod (starCurrent β 0) U ≤ ENNReal.ofReal δ := by
  letI := starCurrent_isProbability hβ hs 0
  have h := ENNReal.ofReal_le_ofReal (le_of_tendsto (pairEvent_limit hβ hs hu hm) he)
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h


end
end IsingLattice.Cylinder
