import Ising4D.formal.MomentResponse

/-!
# Continuity and divergence at a nonsummable endpoint

The extended susceptibility exists without summability. Its real
representative chi is used below only before the endpoint. The
left limit of a single correlation follows from finite-volume
continuity and monotonicity, even at a nonsummable point.
-/

namespace IsingLattice
noncomputable section
open Finset Filter IsingCurrent
open scoped Topology

variable {β γ ξ : ℝ}

theorem G_lipschitz (hs : Summable (G γ)) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 γ) (hy : y ∈ Set.Icc 0 γ) (v : Site) :
    ‖G y v - G x v‖ ≤ ({0,v} : Finset Site).card * (4 * chi γ) * ‖y-x‖ := by
  have h := ((finiteCorr_tendsto hy.1 (pair 0 v)).sub
    (finiteCorr_tendsto hx.1 (pair 0 v))).norm
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop ({0,v} : Finset Site)] with S hS
  exact finiteCorr_lipschitz (supported_pair 0 v) hS hs hx hy

theorem G_continuousOn (hs : Summable (G γ)) (v : Site) :
    ContinuousOn (fun t => G t v) (Set.Icc 0 γ) := by
  intro x hx
  have hi : Tendsto (fun y => y) (𝓝[Set.Icc 0 γ] x) (𝓝 x) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun y => (({0,v} : Finset Site).card : ℝ) * (4 * chi γ) * ‖y-x‖)
      (𝓝[Set.Icc 0 γ] x) (𝓝 0) := by
    simpa using ((hi.sub_const x).norm.const_mul
      ((({0,v} : Finset Site).card : ℝ) * (4 * chi γ)))
  have h : Tendsto (fun y => G y v - G x v) (𝓝[Set.Icc 0 γ] x) (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    exact G_lipschitz hs hx hy v
  simpa only [sub_add_cancel, zero_add] using h.add_const (G x v)

theorem chi_continuousOn (hs : Summable (G γ)) : ContinuousOn chi (Set.Icc 0 γ) := by
  intro x hx
  refine tendsto_tsum_of_dominated_convergence (f := G) (g := G x)
    hs (fun v => (G_continuousOn hs v x hx).tendsto) ?_
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  intro v
  rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg hy.1 v)]
  exact G_mono hy.1 hy.2 v

theorem chi_continuousAt (hβ : 0 < β) (hs : Summable (G β)) : ContinuousAt chi β :=
  (chi_hasDerivAt_of_summable hβ hs).continuousAt

theorem G_tendsto_left (hξ : 0 < ξ) (v : Site) :
    Tendsto (fun t => G t v) (𝓝[<] ξ) (𝓝 (G ξ v)) := by
  have hp : ∀ᶠ b in 𝓝[<] ξ, 0 < b :=
    (eventually_gt_nhds hξ).filter_mono nhdsWithin_le_nhds
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨S,hbS,hS⟩ := (((finiteCorr_tendsto hξ.le (pair 0 v)).eventually_const_lt hb).and
      (eventually_ge_atTop ({0,v} : Finset Site))).exists
    have hd := (finiteCorr_hasDerivAt (supported_pair 0 v) hS ξ).continuousAt
    have hh := (hd.tendsto.eventually_const_lt hbS).filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio ξ))
    filter_upwards [hh,hp] with t ht h0
    exact ht.trans_le (finiteCorr_le S h0.le _)
  · intro b hb
    filter_upwards [hp,eventually_mem_nhdsWithin] with t ht hlt
    exact (G_mono ht.le (le_of_lt hlt) v).trans_lt hb

/-- Divergence of the real susceptibility from the left. Only finite
partial sums at ξ are used. In particular chi ξ is never used. -/
theorem chi_tendsto_atTop (hξ : 0 < ξ)
    (hs : ∀ β ∈ Set.Ico 0 ξ, Summable (G β)) (hns : ¬ Summable (G ξ)) :
    Tendsto chi (𝓝[<] ξ) atTop := by
  apply tendsto_atTop.mpr
  intro M
  have hex : ∃ A : Finset Site, M < ∑ v ∈ A, G ξ v := by
    by_contra! h
    exact hns (summable_of_sum_le (G_nonneg hξ.le) h)
  obtain ⟨A,hA⟩ := hex
  have ht := tendsto_finset_sum (f := fun v t => G t v) (a := G ξ)
    A (fun v _ => G_tendsto_left hξ v)
  have hp : ∀ᶠ b in 𝓝[<] ξ, 0 < b :=
    (eventually_gt_nhds hξ).filter_mono nhdsWithin_le_nhds
  filter_upwards [ht.eventually_const_lt hA,hp,eventually_mem_nhdsWithin] with β hb h0 hlt
  exact hb.le.trans ((hs β ⟨h0.le,hlt⟩).sum_le_tsum A (fun _ _ => G_nonneg h0.le _))

theorem gap_tendsto_left (ξ : ℝ) :
    Tendsto (fun t => ξ-t) (𝓝[>] (0 : ℝ)) (𝓝[<] ξ) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hi : Tendsto (fun t => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using hi.const_sub ξ
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact sub_lt_self ξ ht

theorem thermal_tendsto_zero (hξ : 0 < ξ)
    (hs : ∀ β ∈ Set.Ico 0 ξ, Summable (G β)) (hns : ¬ Summable (G ξ)) :
    Tendsto (fun t => (chi (ξ-t))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((chi_tendsto_atTop hξ hs hns).comp (gap_tendsto_left ξ))

end
end IsingLattice
