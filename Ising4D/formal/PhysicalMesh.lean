import Ising4D.formal.PalmThermal
import Ising4D.formal.ThermalResponse
import Ising4D.formal.Pivotal
import Ising4D.formal.Flow

/-!
# Sample by the value of the infinite spin bubble

For large i we choose a subcritical temperature with B(tᵢ) = i⁴.
Continuity follows from the derivative of the actual infinite bubble
on a summable neighbourhood. Only monotonicity and divergence are
needed to locate adjacent temperature intervals, even if a level is
attained more than once.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Real
open scoped Topology Classical

variable {s t : ℝ}

theorem B_anti (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ betaC) : B t ≤ B s := by
  have hβ := sub_nonneg.mpr ht
  have hγ := sub_nonneg.mpr (hst.trans ht)
  have hp := summable_of_lt_betaC hγ (sub_lt_self _ hs)
  have hq := summable_of_lt_betaC hβ (sub_lt_self _ (hs.trans_le hst))
  exact (G_sq_summable hβ hq).tsum_le_tsum
    (fun x => pow_le_pow_left₀ (G_nonneg hβ _) (G_mono hβ (sub_le_sub_left hst _) x) 2)
    (G_sq_summable hγ hp)

theorem B_continuous (ht : 0 < t) (hc : t < betaC) : ContinuousAt B t := by
  have hβ := sub_pos.mpr hc
  obtain ⟨γ,hγ,hc⟩ := exists_between (sub_lt_self betaC ht)
  have hd := infiniteBubble_hasDerivAt hβ hγ (summable_of_lt_betaC (hβ.trans hγ).le hc)
  exact hd.continuousAt.comp (continuousAt_const.sub continuousAt_id)

theorem level_top : Tendsto (fun i : ℕ => (i:ℝ)^4) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop

def Level (i : ℕ) (t : ℝ) : Prop := 0 < t ∧ t ≤ betaC/2 ∧ B t = (i:ℝ)^4

theorem levels : ∀ᶠ i in atTop, ∃ t, Level i t := by
  filter_upwards [level_top.eventually (eventually_ge_atTop (B (betaC/2)))] with i hi
  obtain ⟨s,hs,hsc,hB⟩ := (show ∀ᶠ s in 𝓝[>] (0:ℝ),
      0 < s ∧ s < betaC/2 ∧ (i:ℝ)^4 ≤ B s from
    eventually_mem_nhdsWithin.and
      (((eventually_lt_nhds (half_pos critical_point_bounds.1)).filter_mono
        nhdsWithin_le_nhds).and (PalmEstimate.bubble_atTop.eventually (eventually_ge_atTop _)))).exists
  have hc : ContinuousOn B (Set.Icc s (betaC/2)) := by
    intro t ht
    exact (B_continuous (hs.trans_le ht.1) (ht.2.trans_lt
      (half_lt_self critical_point_bounds.1))).continuousWithinAt
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hsc.le hc (show (i:ℝ)^4 ∈ _ from ⟨hi,hB⟩)
  exact ⟨u,hs.trans_le hu.1,hu.2,he⟩

def sample (i : ℕ) : ℝ :=
  if h : ∃ t, Level i t then h.choose else betaC/2

theorem sample_level : ∀ᶠ i in atTop, Level i (sample i) := by
  filter_upwards [levels] with i hi
  rw [sample,dif_pos hi]
  exact hi.choose_spec

theorem sample_drop : ∀ᶠ i in atTop, sample (i+1) < sample i := by
  filter_upwards [sample_level,(tendsto_add_atTop_nat 1).eventually sample_level] with i h₁ h₂
  by_contra! h
  have hu := B_anti h₁.1 h (h₂.2.1.trans (half_le_self critical_point_bounds.1.le))
  rw [h₂.2.2,h₁.2.2] at hu
  exact not_le_of_gt (pow_lt_pow_left₀ (by exact_mod_cast Nat.lt_succ_self i)
    (Nat.cast_nonneg i) (by norm_num : (4:ℕ) ≠ 0)) hu

theorem sample_limit : Tendsto sample atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,sample_level.mono
    (fun _ h => h.1)⟩
  · exact fun a ha => sample_level.mono fun _ h => ha.trans h.1
  intro a ha
  filter_upwards [sample_level,level_top.eventually (eventually_gt_atTop (B a))] with i hi hh
  by_contra! h
  have hu := B_anti ha h (hi.2.1.trans (half_le_self critical_point_bounds.1.le))
  rw [hi.2.2] at hu
  exact not_le_of_gt hh hu

/-- The whole tail is covered by closed sample intervals. No strict
monotonicity of the physical correlation function is used. -/
theorem between_samples (N : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ i ≥ N, sample (i+1) ≤ t ∧ t ≤ sample i := by
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop N).and sample_level).exists
  filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds hs.1).filter_mono
    nhdsWithin_le_nhds] with t ht hp
  have hx : ∃ m : ℕ, n ≤ m ∧ sample m ≤ t :=
    ((eventually_ge_atTop n).and
      ((tendsto_nhdsWithin_iff.mp sample_limit).1.eventually_le_const ht)).exists
  have hq := Nat.find_spec hx
  have hlt : n < Nat.find hx := lt_of_le_of_ne hq.1 (by
    intro e
    apply not_le_of_gt hp
    rw [e]
    exact hq.2)
  refine ⟨Nat.find hx - 1,by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hx)]; exact hq.2,?_⟩
  exact le_of_not_ge (fun h => Nat.find_min hx (show Nat.find hx - 1 < Nat.find hx by omega)
    ⟨by omega,h⟩)

end
end IsingLattice.Thermal.Physical
