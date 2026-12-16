import Ising4D.formal.ChargeTemp
import Ising4D.formal.ChargeAnnulus

/-!
# Global coupling bounded by the local price

No remote terminal occurs in the comparison of g with w. Restrict
the disconnection test first, then restore the outer holes in each
row separately. The diagonal correction is kept explicitly.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter MeasureTheory IsingCurrent CurrentSwitch Cylinder
open scoped Classical Topology

variable {β γ B C u : ℝ} {d r : ℕ}

theorem window_restore (hg : GapScale γ B C d r)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hub : β ≤ γ) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (a b : Site) :
    freeWindowPrice β u F d a b (star β) (star β) ≤
      freeWindowPrice β u (F ∩ ↑(box r)) d a b (star β) (star β) + 2*gapError B C d r := by
  have hh := star_bound hβ hs
  let T := F ∩ ↑(box r)
  refine le_of_tendsto_of_tendsto (windowPrice_tendsto hβ hs hu F d a b hh hh)
    ((windowPrice_tendsto hβ hs hu T d a b hh hh).add_const _) ?_
  filter_upwards [eventually_site 0,eventually_site a,eventually_site b] with S ho ha hb
  let x : S := ⟨a,ha⟩
  let y : S := ⟨b,hb⟩
  let p : S := ⟨0,ho⟩
  have h0 (v : S) := star_nonneg hβ hs v.val
  have hw (v : S) : heldRow β u S F T d v (star β) (gapError B C d r) := by
    intro t ht f ho hf
    have hv := restore_arm hg hβ hub hu F v _ (star_nonneg hβ hs) (masked_star hβ hs hu F v) ht f ho hf
    rw [mul_one] at hv
    exact hv
  change windowPrice β u F d x.val y.val (star β) (star β) S ≤
    windowPrice β u T d x.val y.val (star β) (star β) S + _
  rw [windowPrice_mask β u F d p x y rfl,windowPrice_mask β u T d p x y rfl,two_mul]
  exact Price.Held.localJ_le (hw x) (hw y)
    (Modified.profile_nonneg (varied_nonneg hβ hu.1 F) S)
    (Modified.profile_nonneg (varied_nonneg hβ hu.1 T) S)
    (terminalWeight_nonneg h0 _ _) (terminalWeight_nonneg h0 _ _) (terminalWeight_nonneg h0 _ _)
    (masked_star hβ hs hu T x) (masked_star hβ hs hu F y) (masked_star hβ hs hu T y)
    (gap_nonneg hg) _ _ (fun _ h => h) (fun _ h => h)

set_option maxRecDepth 4096 in
theorem density_restore (hg : GapScale γ B C d r)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hub : β ≤ γ) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) :
    freeDensity β F d (star β) (star β) u ≤
      freeDensity β (F ∩ ↑(box r)) d (star β) (star β) u + 32*gapError B C d r := by
  have he : 32*gapError B C d r = ∑ _ ∈ incidentEdges 0, 4*gapError B C d r := by
    rw [sum_const,incident_card,nsmul_eq_mul]
    ring
  rw [freeDensity,freeDensity,atOrigin,atOrigin,he,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  linarith only [window_restore hg hβ hs hub hu F e.val.1 e.val.2]

theorem U_restore (hg : GapScale γ B C d r)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hub : β ≤ γ) (F : Set Site) :
    U β d F ≤ U β d (F ∩ ↑(box r)) + 32*β*gapError B C d r := by
  have hi (T : Set Site) :=
    freeDensity_integrable hβ hs T d (star_bound hβ hs) (star_bound hβ hs)
  have hc : IntervalIntegrable (fun _ => 32*gapError B C d r) volume 0 β :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on hβ (hi F) ((hi (F ∩ ↑(box r))).add hc)
    (fun _ hu => density_restore hg hβ hs hub hu F)
  rw [intervalIntegral.integral_add (hi _) hc,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,show β*(32*gapError B C d r) = 32*β*gapError B C d r by ring] at h
  exact h

theorem starCharge_le_U (hβ : 0 ≤ β) (hs : Summable (G β)) (P : Finset Site) (d : ℕ) :
    starCharge β P 0 ≤ U β d (earlier 0 P) + (chi β)⁻¹^2 := by
  have hf : 0 ∉ earlier 0 P := by
    rcases em (0 ∈ earlier 0 P) with h|h
    · obtain ⟨_,i,_,hi⟩ := (mem_earlier _ _ _).mp h
      exact (lt_irrefl _ hi).elim
    exact h
  have h := charge_le_cLocal hβ hs _ hf d (star_bound hβ hs) (star_nonneg hβ hs)
  rw [starCharge,U]
  simp only [siteCharge,star,one_div,tsum_mul_left] at h ⊢
  rw [div_eq_mul_inv,mul_comm]
  rw [← sq] at h
  exact h

theorem g_le_w (hg : GapScale γ B C d r)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hub : β ≤ γ) :
    g β ≤ w β d r + 32*β*gapError B C d r + (chi β)⁻¹^2 := by
  let W := palmWeights hβ hs 0
  let e := 32*β*gapError B C d r + (chi β)⁻¹^2
  have h1 (P : Finset Site) : |starCharge β P 0| ≤ 1 := by
    rw [abs_of_nonneg (starCharge_bounds hβ hs _ _).1]
    exact (starCharge_bounds hβ hs _ _).2
  have h2 (P : Finset Site) : |localPrice (U β d) r P| ≤ 16*β := by
    unfold localPrice
    rw [abs_of_nonneg (U_bounds hβ hs _ _).1]
    exact (U_bounds hβ hs _ _).2
  have h3 (P : Finset Site) : |localPrice (U β d) r P + e| ≤ 16*β + |e| :=
    (abs_add _ _).trans (add_le_add (h2 P) le_rfl)
  have ht := W.avg_le h1 h3 (fun P => (starCharge_le_U hβ hs P d).trans
    ((add_le_add_right (U_restore hg hβ hs hub (earlier 0 P)) _).trans_eq (add_assoc _ _ _)))
  rw [W.avg_add h2 (g := fun _ => e) (N := |e|) (fun _ => le_rfl),W.avg_const] at ht
  rw [g_charge hβ hs,add_assoc]
  exact ht

end
end IsingLattice.Charges
