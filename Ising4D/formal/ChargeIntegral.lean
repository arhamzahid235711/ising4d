import Ising4D.formal.ChargeDensity
import Ising4D.formal.ContactIntegral
import Ising4D.formal.ChargeMix
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Local deletion prices on the summable Ising lattice

Keep the radius d, the two terminal weights and the set of holes fixed
during exhaustion. A bounded interval integral then gives the local cost
with the same coupling u on all eight incident bonds. The direct upper
bound for the true charge holds for every deletion set avoiding zero.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter MeasureTheory IsingCurrent Cylinder Depleted
open scoped Classical Topology

variable {β M N : ℝ} {h k : Site → ℝ}

theorem integrate_density {R : Finset Site → ℝ → ℝ} {L : ℝ → ℝ} {C : ℝ}
    (hβ : 0 ≤ β) (hc : ∀ᶠ S in atTop, IntervalIntegrable (R S) volume 0 β)
    (hb : ∀ u ∈ Set.Icc 0 β, ∀ S, ‖R S u‖ ≤ C)
    (ht : ∀ u ∈ Set.Icc 0 β, Tendsto (fun S => R S u) atTop (𝓝 (L u))) :
    Tendsto (fun S => ∫ u in (0 : ℝ)..β, R S u) atTop (𝓝 (∫ u in (0 : ℝ)..β, L u)) := by
  have hi {u : ℝ} (hu : u ∈ Set.uIoc 0 β) : u ∈ Set.Icc 0 β := by
    rw [Set.uIoc_of_le hβ] at hu
    exact Set.Ioc_subset_Icc_self hu
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    ?_ (Eventually.of_forall (fun S => Eventually.of_forall (fun u hu => hb u (hi hu) S)))
    intervalIntegrable_const (Eventually.of_forall (fun u hu => ht u (hi hu)))
  exact hc.mono (fun S hs => hs.def'.aestronglyMeasurable)

def finiteLocalCost (β : ℝ) (F : Set Site) (d : ℕ) (h k : Site → ℝ) (S : Finset Site) : ℝ :=
  ∫ u in (0 : ℝ)..β, density β F d h k S u

def cLocal (β : ℝ) (F : Set Site) (d : ℕ) (h k : Site → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..β, freeDensity β F d h k u

def star (β : ℝ) (_ : Site) : ℝ := 1 / chi β

def U (β : ℝ) (d : ℕ) (F : Set Site) : ℝ := cLocal β F d (star β) (star β)

def w (β : ℝ) (d r : ℕ) : ℝ := priceMean β (U β d) r

theorem finiteLocalCost_eq (β : ℝ) (F : Set Site) (d : ℕ) (h k : Site → ℝ)
    {S : Finset Site} (p : S) (hp : p.val = 0) (hw : incidentEdges 0 ⊆ window S) :
    finiteLocalCost β F d h k S = Price.localCost (spinGraph S) β p (pullback S F)
      (fun x => h x.val) (fun y => k y.val) (spinRadius S) d := by
  rw [finiteLocalCost,density_eq β F d h k p hp hw,Price.localCost]

theorem finiteLocalCost_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Set Site)
    (d : ℕ) (hh : ∀ x, |h x| ≤ M) (hk : ∀ x, |k x| ≤ N) :
    Tendsto (finiteLocalCost β F d h k) atTop (𝓝 (cLocal β F d h k)) := by
  refine integrate_density (R := density β F d h k) hβ ?_
    (fun _ hu => density_bound hβ hs hu F d hh hk)
    (fun _ hu => density_tendsto hβ hs hu F d hh hk)
  filter_upwards [eventually_site 0, eventually_window (incidentEdges 0)] with S h0 hw
  rw [density_eq β F d h k (⟨0,h0⟩ : S) rfl hw]
  exact Price.integrable_localContact _ _ _ _ _ _ _ _ hβ

theorem cLocal_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Set Site)
    (d : ℕ) (hh : ∀ x, |h x| ≤ M) (hk : ∀ x, |k x| ≤ N)
    (hh0 : ∀ x, 0 ≤ h x) (hk0 : ∀ x, 0 ≤ k x) :
    0 ≤ cLocal β F d h k := by
  refine ge_of_tendsto (finiteLocalCost_tendsto hβ hs F d hh hk) (Eventually.of_forall fun S => ?_)
  exact intervalIntegral.integral_nonneg hβ (fun _ hu => density_nonneg hβ hu F d hh0 hk0 S)

theorem cLocal_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Set Site)
    (d : ℕ) (hh : ∀ x, |h x| ≤ M) (hk : ∀ x, |k x| ≤ N) :
    ‖cLocal β F d h k‖ ≤ 16*(M*N*(chi β)^2)*β := by
  refine le_of_tendsto (finiteLocalCost_tendsto hβ hs F d hh hk).norm (Eventually.of_forall fun S => ?_)
  have hb : ∀ u ∈ Set.uIoc 0 β, ‖density β F d h k S u‖ ≤ 16*(M*N*(chi β)^2) := by
    rw [Set.uIoc_of_le hβ]
    exact fun _ hu => density_bound hβ hs (Set.Ioc_subset_Icc_self hu) F d hh hk S
  simpa only [sub_zero,abs_of_nonneg hβ] using intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem star_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (x : Site) : 0 ≤ star β x :=
  div_nonneg zero_le_one (chi_pos hβ hs).le

theorem star_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (x : Site) :
    |star β x| ≤ 1 / chi β := le_of_eq (abs_of_nonneg (star_nonneg hβ hs x))

theorem U_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (d : ℕ) (F : Set Site) :
    0 ≤ U β d F ∧ U β d F ≤ 16*β := by
  have h0 := star_nonneg hβ hs
  have hm := star_bound hβ hs
  have he := cLocal_nonneg hβ hs F d hm hm h0 h0
  have ht := cLocal_bound hβ hs F d hm hm
  have hχ := (chi_pos hβ hs).ne'
  rw [Real.norm_eq_abs,abs_of_nonneg he] at ht
  refine ⟨he,ht.trans_eq ?_⟩
  field_simp
  ring

/-- The infinite-volume upper bound retains every pre-existing hole.
A comparison with only the local holes is still needed at this stage. -/
theorem charge_le_cLocal (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Set Site)
    (hf : 0 ∉ F) (d : ℕ) (hh : ∀ x, |h x| ≤ M) (hh0 : ∀ x, 0 ≤ h x) :
    (∑' x, h x * addCost β x F 0) ≤ cLocal β F d h (star β) + h 0 * (1 / chi β) := by
  refine le_of_tendsto_of_tendsto (testedCost_tendsto hβ hs F h hh)
    ((finiteLocalCost_tendsto hβ hs F d hh (star_bound hβ hs)).add_const _) ?_
  filter_upwards [eventually_site 0, eventually_window (incidentEdges 0)] with S h0 hw
  let p : S := ⟨0,h0⟩
  rw [testedCost_in β F p rfl h,finiteLocalCost_eq β F d h _ p rfl hw]
  exact Price.charge_le_localCost (spinGraph S) β p (pullback S F) (fun x => h x.val)
    (palmWeight S β) (spinRadius S) d hβ hf (fun x => hh0 x.val) (weight_nonneg hβ hs S)

theorem remote_charge_le (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Set Site)
    (hf : 0 ∉ F) (d : ℕ) (x : Site) (hx : x ≠ 0) :
    addCost β x F 0 ≤ cLocal β F d (pointWeight x) (star β) := by
  have h (y) : |pointWeight x y| ≤ 1 := by unfold pointWeight; split <;> simp
  have hh (y) : 0 ≤ pointWeight x y := by unfold pointWeight; split <;> simp
  have ht := charge_le_cLocal hβ hs F hf d h hh
  rw [tsum_eq_single x (fun y hy => by simp [pointWeight,hy])] at ht
  simpa only [pointWeight,if_true,if_neg (Ne.symm hx),zero_mul,one_mul,add_zero] using ht

end
end IsingLattice.Charges
