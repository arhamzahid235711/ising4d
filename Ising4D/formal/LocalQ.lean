import Ising4D.formal.LocalTail
import Ising4D.formal.Direction
import Ising4D.formal.AGLimit

/-!
# q as the limit of current disconnection in growing windows

Choose the roots 0 and e. Each current of sources root,terminal is
weighted by its own free two-point function and the full susceptibility
denominator. This is exactly the use of the unnormalised source mass W
divided by χ. Missing terminals are discarded in finite volumes. No
limit is taken at criticality.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Endpoint Finset Filter
open scoped Topology Classical

/-- Endpoint summand in the ambient finite volume S with observation
restricted to D. Missing labels are tested before parity cancellation. -/
def restrictedLocalJ (β : ℝ) (e : Site) (D S : Finset Site) (p : Site × Site) : ℝ :=
  if 0 ∈ S ∧ p.1 ∈ S ∧ e ∈ S ∧ p.2 ∈ S then finiteLocalJ β D 0 p.1 e p.2 S else 0

def finiteLocalQ (β : ℝ) (e : Site) (D S : Finset Site) : ℝ :=
  (∑' p, restrictedLocalJ β e D S p) / (chi β)^2

/-- Weighted mass in the infinite free current window law. -/
def localQ (β : ℝ) (e : Site) (D : Finset Site) : ℝ :=
  (∑' p : Site × Site, localJ β D 0 p.1 e p.2) / (chi β)^2

def qR (β : ℝ) (e : Site) (r : ℕ) : ℝ := localQ β e (box r)

def qInfinity (β : ℝ) (e : Site) : ℝ := ⨅ r, qR β e r

variable {β : ℝ}

theorem restrictedLocalJ_bound (hβ : 0 ≤ β) (e : Site) (D S : Finset Site) (p : Site × Site) :
    ‖restrictedLocalJ β e D S p‖ ≤ G β (p.1-0) * G β (p.2-e) := by
  rw [Real.norm_eq_abs,restrictedLocalJ]
  split
  · rw [abs_of_nonneg (finiteLocalJ_nonneg hβ _ _ _ _ _ _)]
    exact finiteLocalJ_le hβ _ _ _ _ _ _
  · rw [abs_zero]
    exact mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _)

theorem restrictedLocalJ_tendsto (hβ : 0 ≤ β) (e : Site) (D : Finset Site) (p : Site × Site) :
    Tendsto (fun S => restrictedLocalJ β e D S p) atTop (𝓝 (localJ β D 0 p.1 e p.2)) := by
  apply (finiteLocalJ_tendsto hβ D 0 p.1 e p.2).congr'
  filter_upwards [eventually_site 0, eventually_site p.1, eventually_site e, eventually_site p.2]
    with S h0 hx he hy
  exact (if_pos ⟨h0,hx,he,hy⟩).symm

theorem finiteLocalQ_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) (D : Finset Site) :
    Tendsto (finiteLocalQ β e D) atTop (𝓝 (localQ β e D)) :=
  (tendsto_tsum_of_dominated_convergence (f := restrictedLocalJ β e D)
    (AG.mass_majorant hs 0 e) (restrictedLocalJ_tendsto hβ e D)
    (Eventually.of_forall (restrictedLocalJ_bound hβ e D))).div_const _

theorem localJ_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (D : Finset Site) (a b : Site) :
    Summable (fun p : Site × Site => localJ β D a p.1 b p.2) :=
  Summable.of_nonneg_of_le (fun _ => localJ_nonneg hβ _ _ _ _ _)
    (fun _ => localJ_le hβ _ _ _ _ _) (AG.mass_majorant hs a b)

theorem localQ_nonneg (hβ : 0 ≤ β) (e : Site) (D : Finset Site) : 0 ≤ localQ β e D :=
  div_nonneg (tsum_nonneg fun _ => localJ_nonneg hβ _ _ _ _ _) (sq_nonneg _)

theorem localQ_le_one (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) (D : Finset Site) :
    localQ β e D ≤ 1 := by
  apply (div_le_one (sq_pos_of_pos (chi_pos hβ hs))).mpr
  have hm := AG.mass_majorant hs 0 e
  refine ((localJ_summable hβ hs D 0 e).tsum_le_tsum
    (fun _ => localJ_le hβ _ _ _ _ _) hm).trans_eq ?_
  rw [← (G_row_summable hs 0).tsum_mul_tsum (G_row_summable hs e) hm, G_row_tsum, G_row_tsum,sq]

theorem localQ_antitone (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) :
    Antitone (localQ β e) := by
  intro D F h
  exact div_le_div_of_nonneg_right ((localJ_summable hβ hs F 0 e).tsum_le_tsum
    (fun p => localJ_antitone hβ 0 p.1 e p.2 h) (localJ_summable hβ hs D 0 e)) (sq_nonneg _)

theorem qR_antitone (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) :
    Antitone (qR β e) := fun _ _ h => localQ_antitone hβ hs e (box_mono h)

theorem q_eq_endpoint_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) (he : l1 e = 1) :
    q β = (∑' p : Site × Site, J β 0 p.1 e p.2) / (chi β)^2 := by
  rw [AG.translate_mass hβ 0 e, sub_zero,q_fixed hβ hs e he]

theorem localQ_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) (he : l1 e = 1) :
    Tendsto (localQ β e) atTop (𝓝 (q β)) := by
  rw [q_eq_endpoint_sum hβ hs e he]
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun D (p : Site × Site) => localJ β D 0 p.1 e p.2)
    (AG.mass_majorant hs 0 e) (fun p => localJ_tendsto hβ hs 0 p.1 e p.2)
    (Eventually.of_forall fun D p => ?_)).div_const _
  rw [Real.norm_eq_abs, abs_of_nonneg (localJ_nonneg hβ _ _ _ _ _)]
  exact localJ_le hβ _ _ _ _ _

theorem qR_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) (he : l1 e = 1) :
    Tendsto (qR β e) atTop (𝓝 (q β)) := (localQ_tendsto hβ hs e he).comp tendsto_box

/-- The definition by decreasing disconnection events agrees with the
spin formula used to differentiate the susceptibility. -/
theorem qInfinity_eq (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) (he : l1 e = 1) :
    qInfinity β e = q β := by
  have hb : BddBelow (Set.range (qR β e)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r,rfl⟩
    exact localQ_nonneg hβ e (box r)
  exact tendsto_nhds_unique (tendsto_atTop_ciInf (qR_antitone hβ hs e) hb)
    (qR_tendsto hβ hs e he)

/-- The two directed limits can also be taken together, along any
cofinal ambient volumes and observation windows. -/
theorem finiteLocalQ_joint {ι : Type*} {l : Filter ι} (hβ : 0 ≤ β)
    (hs : Summable (G β)) (e : Site) (he : l1 e = 1) (D S : ι → Finset Site)
    (hD : Tendsto D l atTop) (hS : Tendsto S l atTop) :
    Tendsto (fun i => finiteLocalQ β e (D i) (S i)) l (𝓝 (q β)) := by
  rw [q_eq_endpoint_sum hβ hs e he]
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun i => restrictedLocalJ β e (D i) (S i))
    (AG.mass_majorant hs 0 e) ?_
    (Eventually.of_forall fun _ => restrictedLocalJ_bound hβ _ _ _)).div_const _
  intro p
  have hl := (disconnection_tendsto hβ 0 p.1 e p.2).comp hS
  have hu := hl.add ((rowTail_tendsto hs p.1).comp hD)
  rw [add_zero] at hu
  have ht : Tendsto (fun i => finiteLocalJ β (D i) 0 p.1 e p.2 (S i)) l
      (𝓝 (J β 0 p.1 e p.2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
      (fun i => disconnection_le_finiteLocalJ hβ _ _ _ _ _ _)
      (fun i => finiteLocalJ_error hβ hs _ _ _ _ _ _)
  refine ht.congr' ?_
  filter_upwards [hS.eventually (eventually_site 0), hS.eventually (eventually_site p.1),
    hS.eventually (eventually_site e), hS.eventually (eventually_site p.2)] with i h0 hx hv hy
  exact (if_pos ⟨h0,hx,hv,hy⟩).symm

end
end IsingLattice
