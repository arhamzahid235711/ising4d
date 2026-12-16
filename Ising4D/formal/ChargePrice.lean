import Ising4D.formal.ChargeHeld

/-!
# Integration of the two single-arm comparison errors

In each direction one row has a deterministic terminal with full
normalization G(x), and the opposite row is weighted by 1/χ. Integrate
the error in both assignments, then take the free limit at fixed
coupling. The resulting functional is suitable for the Palm upper bound.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter MeasureTheory IsingCurrent Cylinder Depleted
open scoped Classical Topology

variable {S : Finset Site} {β δ ε τ : ℝ} {x : Site} {F T : Set Site} {d r : ℕ}

/-- This additive error is already in units of the full spin kernel. -/
def priced (β : ℝ) (d : ℕ) (τ : ℝ) (F : Set Site) : ℝ := U β d F + τ

theorem priced_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (d : ℕ) (hτ : 0 ≤ τ)
    (F : Set Site) : 0 ≤ priced β d τ F ∧ priced β d τ F ≤ 16 * β + τ :=
  ⟨add_nonneg (U_bounds hβ hs d F).1 hτ,add_le_add_right (U_bounds hβ hs d F).2 _⟩

theorem finiteLocalCost_held (hβ : 0 ≤ β) (hs : Summable (G β))
    (hε : 0 ≤ ε) (p : S) (hp : p.val = 0) (hw : incidentEdges 0 ⊆ window S)
    (ht : ∀ u ∈ Set.Icc 0 β, Trial β u S F T d x δ ε) :
    finiteLocalCost β F d (remote β x) (star β) S ≤
      finiteLocalCost β T d (star β) (star β) S + β * (16*(δ+ε)) := by
  have hi (W : Set Site) (h k : Site → ℝ) :
      IntervalIntegrable (density β W d h k S) volume 0 β := by
    rw [density_eq β W d h k p hp hw]
    exact Price.integrable_localContact _ _ _ _ _ _ _ _ hβ
  have hc : IntervalIntegrable (fun _ : ℝ => 16*(δ+ε)) volume 0 β := intervalIntegrable_const
  have hb := intervalIntegral.integral_mono_on hβ (hi F (remote β x) (star β))
    ((hi T (star β) (star β)).add hc) (fun u hu => density_held hβ hs hu hε p hp hw (ht u hu))
  rw [intervalIntegral.integral_add (hi T (star β) (star β)) hc,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at hb
  exact hb

theorem cLocal_held (hβ : 0 ≤ β) (hs : Summable (G β)) (hε : 0 ≤ ε)
    (ht : ∀ᶠ S : Finset Site in atTop, ∀ u ∈ Set.Icc 0 β, Trial β u S F T d x δ ε) :
    cLocal β F d (remote β x) (star β) ≤ U β d T + β * (16*(δ+ε)) := by
  have hw := star_bound hβ hs
  refine le_of_tendsto_of_tendsto (finiteLocalCost_tendsto hβ hs F d (remote_bound hβ x) hw)
    ((finiteLocalCost_tendsto hβ hs T d hw hw).add_const _) ?_
  filter_upwards [eventually_site 0,eventually_window (incidentEdges 0),ht] with D h0 hp hd
  exact finiteLocalCost_held hβ hs hε (⟨0,h0⟩ : D) rfl hp hd

theorem charge_le_remote (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : 0 ∉ F)
    (d : ℕ) (hx : x ≠ 0) :
    addCost β x F 0 ≤ G β x * cLocal β F d (remote β x) (star β) := by
  by_cases hz : G β x = 0
  · rw [hz,zero_mul]
    have he := (addCost_bounds hβ hs x 0 F).2
    rwa [zero_sub,G_neg hβ,hz] at he
  have h := charge_le_cLocal hβ hs F hf d (remote_bound hβ x) (remote_nonneg hβ x)
  rw [tsum_eq_single x (fun y hy => by simp [remote,pointWeight,hy])] at h
  have hx0 : remote β x 0 = 0 := by simp [remote,pointWeight,hx.symm]
  have hxx : remote β x x = (G β x)⁻¹ := by simp [remote,pointWeight]
  rw [hxx,hx0,zero_mul,add_zero,inv_mul_eq_div] at h
  rw [mul_comm]
  exact (div_le_iff₀ ((G_nonneg hβ _).lt_of_ne (Ne.symm hz))).mp h

/-- The local comparison is used for every choice of exterior holes.
The volume threshold may depend on F. It is uniform in the incident
strength u. No normalized current probability appears in this step. -/
theorem chargeUpper_of_trial (hβ : 0 ≤ β) (hs : Summable (G β)) (hx : x ≠ 0) (hε : 0 ≤ ε)
    (he : β * (16*(δ+ε)) ≤ τ)
    (ht : ∀ F : Set Site, 0 ∉ F → ∀ᶠ S : Finset Site in atTop,
      ∀ u ∈ Set.Icc 0 β, Trial β u S F (F ∩ ↑(box r)) d x δ ε) :
    ChargeUpper β x r (priced β d τ) := by
  intro W hw
  exact (charge_le_remote hβ hs hw d hx).trans (mul_le_mul_of_nonneg_left
    ((cLocal_held hβ hs hε (ht W hw)).trans (add_le_add le_rfl he)) (G_nonneg hβ _))

end
end IsingLattice.Charges
