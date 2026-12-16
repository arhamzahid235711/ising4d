import Ising4D.formal.RatePins
import Ising4D.formal.ThreeGrid
import Ising4D.formal.NarrowStep

/-!
# The actual two meshes for the ordered price

The mesh order and both local windows use the earlier temperature t.
The full row mass and all current strengths use s. The exact geometric
profiles are constructed before any holes or partial bond strengths.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section

open Real Filter Charges Narrow PalmEstimate Grid
open scoped Topology

def layerError (t : ℝ) := logPrice (radius 375 t) (radius 365 t)

def priceCap (t : ℝ) := 1 / T t ^ 10

def trialCap (t : ℝ) :=
  betaC * (16 * ((gapError 2 irCost (radius 395 t) (radius 385 t) *
    rootCost (betaC/2) + layerError t) + gapError 2 irCost (radius 395 t) (radius 385 t)))

structure RateGrid (t s : ℝ) where
  grid : PriceGrid (betaC-s) (radius 395 t) (radius 385 t) (radius 365 t)
    (priceCap t) (threshold s)
  row : grid.B = 2
  ir : grid.C = irCost
  inner : grid.m = radius 375 t
  mass : 121 * grid.Z^4 * grid.ρ ≤ layerError t

theorem layer_rapid : Rapid layerError :=
  Rapid.mesh (by norm_num : (0:ℝ) < 365) (by norm_num : (365:ℝ) < 375)

theorem trial_rapid : Rapid trialCap := by
  have hp := Rapid.gap (by norm_num : (0:ℝ) < 385) (by norm_num : (385:ℝ) < 395)
  have hc := critical_point_bounds.1.le
  have hr : 0 ≤ rootCost (betaC/2) := Finset.sum_nonneg fun _ _ =>
    inv_nonneg.mpr (G_nonneg (div_nonneg hc zero_le_two) _)
  exact (Poly.const hc).mul_rapid ((Poly.const (by norm_num : (0:ℝ) ≤ 16)).mul_rapid
    (((hp.mul (Poly.const hr)).add layer_rapid).add hp))

theorem trial_price {t s ρ Z : ℝ} (hs : 0 < s) (hu : s ≤ betaC / 2)
    (h : 121 * Z^4 * ρ ≤ layerError t) (he : 0 ≤ trialCap t) :
    trialError (betaC-s) (betaC/2) 2 irCost (radius 395 t) (radius 385 t) ρ Z ≤ trialCap t := by
  have hb : 0 ≤ betaC-s := by linarith only [hu,hs]
  have hc := critical_point_bounds.1
  let x := 16 * ((gapError 2 irCost (radius 395 t) (radius 385 t) *
    rootCost (betaC/2) + layerError t) + gapError 2 irCost (radius 395 t) (radius 385 t))
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right he hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sub_le_self betaC hs.le) hx)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl h) le_rfl) (by norm_num : (0:ℝ) ≤ 16)) hb

theorem rate_grid : ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → Nonempty (RateGrid t s) := by
  obtain ⟨c,m₀,hc⟩ := lattice_ceiling
  obtain ⟨K₀,hK⟩ := eventually_atTop.mp
    (hc.eventual_meshes.and ((eventual_plan (by norm_num : (0:ℝ) ≤ 2) criticalIR_pos.le
      hc.positive 1).and discount_le))
  obtain ⟨J,hJ⟩ := fit (by norm_num : (0:ℝ) < 2/(375-365))
    (by norm_num : (0:ℝ)<1/100) (le_refl 16) K₀ m₀
  have ha : (0:ℝ) < 365 := by norm_num
  have hab : (365:ℝ) < 375 := by norm_num
  filter_upwards [CutoffRange.eventually,grid_cutoff,radius_bounds ha,radius_bounds (ha.trans hab),
    (radius_top (ha.trans hab)).eventually_ge_atTop m₀,Temperature.radius_lt ha hab,
    Temperature.radius_gap_le ha hab,(radius_log_top ha).eventually_ge_atTop J,
    threshold_price ha hc.positive,trial_rapid 10,
    Temperature.radius_lt (by norm_num : (0:ℝ) < 375) (by norm_num : (375:ℝ) < 385),
    gap_scale (by norm_num : (0:ℝ) < 385) (by norm_num : (385:ℝ) < 395),
    (eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t ht hcut hu hv hm hr hg hj he ht' hroom hgap hβ s hs
  let M := radius 365 t
  let m := radius 375 t
  let K := Grid.order (logGap m M)
  have hM := uniform_cutoff (hcut.restrict ht.1.le hu.2.2.2.2.2) hs.2.1
  have hw := hs.2.1.trans hβ
  have hb : betaC/2 ≤ betaC-s := by linarith only [hw]
  obtain ⟨h₀,_,h₁,h₂,h₃,h₄,h₅⟩ := hJ ((by decide : 1 ≤ 2).trans hv.1) hr hj hg
  rw [max_eq_left hm] at h₂
  obtain ⟨hu',hv',hd⟩ := hK K h₀
  obtain ⟨u,v⟩ := hu' hs.1 hw hM hm h₂ h₃
  have h1 := summable_of_lt_betaC u.temperature.1 (sub_lt_self _ hs.1)
  have h2 := inv_nonneg.mpr (zero_le_one.trans (chi_ge_one u.temperature.1 h1))
  obtain ⟨p⟩ := hv' M _ h₃ h2 (hM.near hs.1 hw)
  have hcost : 121 * size K ^ 4 * decay K ≤ layerError t := hd.trans h₅
  have hcap : trialCap t ≤ priceCap t := (le_div_iff₀ (pow_pos ht.pos 10)).mpr ht'.2
  let g : PriceGrid (betaC-s) (radius 395 t) (radius 385 t) M (priceCap t) (threshold s) :=
    ⟨betaC/2,2,irCost,c,(chi (betaC-s))⁻¹,decay K/2,decay K,decay K/2,decay K,
      size K,16,2^K,K^3,m,level (2^K) m (K^3),half_pos critical_point_bounds.1,hb,
      hgap,hroom,u,le_rfl,v,p,half_pos (decay_pos K),le_rfl,by norm_num,h₁,h₄,he s hs,
      (trial_price hs.1 hw hcost ht'.1).trans hcap⟩
  exact ⟨⟨g,rfl,rfl,rfl,hcost⟩⟩

end
end IsingLattice.Thermal.Physical
