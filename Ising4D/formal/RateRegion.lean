import Ising4D.formal.RateDiscard

/-!
# The common geometric region of all three comparisons

The annular exclusion cost, the ordered cut at R(330), and the
matching total use the same retained poles. No order or lattice
symmetry of the two external roots is needed.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section

open Real Filter Charges Narrow PalmEstimate Finset
open scoped Topology

variable {t s : ℝ} {a b : Site}

/-- The same hypotheses suffice for all root pairs and their translations. -/
def Separated (t : ℝ) (a b : Site) : Prop :=
  ∀ z ∈ ({a,b,a-b} : Finset Site), radius 350 t ≤ maxRadius z ∧ maxRadius z ≤ 2 * radius 350 t

def markSpan (t : ℝ) := 2 * radius 350 t

structure PriceRegion (t s : ℝ) : Prop where
  cut : CutoffRange s
  sizes : 0 < radius 340 t
  room : radius 385 t ≤ priorRadius t
  space : markSpan t + radius 340 t ≤ priorRadius t
  start : radius 360 t ≤ radius 325 t
  finish : priorRadius t + radius 385 t + markSpan t ≤ radius 325 t
  large : 4*markSpan t ≤ radius 325 t
  end_le : radius 325 t ≤ farRadius s
  restore : priorRadius t + radius 385 t = radius 330 t
  shift : 4 * radius 375 t ≤ radius 360 t
  mesh : radius 365 t < radius 363 t
  outer : radius 365 t ≤ radius 360 t
  localJ : radius 395 t ≤ radius 375 t
  inner : radius 385 t + 1 ≤ radius 375 t
  nested : radius 385 t ≤ radius 360 t
  poles : ∀ z, radius 350 t ≤ maxRadius z →
    MarkRegion (threshold s) z 0 (radius 360 t) (radius 351 t) (farRadius s) (binCount s)

theorem PriceRegion.roots (h : PriceRegion t s) (g : Separated t a b) :
    ∀ z ∈ ({a,b,a-b} : Finset Site), z ∈ box (markSpan t) ∧
      MarkRegion (threshold s) z 0 (radius 360 t) (radius 351 t) (farRadius s) (binCount s) :=
  fun z hz => ⟨maxRadius_le.mp (g z hz).2,h.poles z (g z hz).1⟩

theorem earlier_distance (k : ℝ) (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, 0 < s → s ≤ t → radius k t ≤ farRadius s := by
  filter_upwards [CutoffRange.eventually,eventually_prefix CutoffRange.eventually,
    radius_bounds hk] with t ht hv hr s hs hst
  have hz := hv s ⟨hs,hst⟩
  apply hr.2.2.2.2.2.trans
  exact Nat.floor_mono (Real.exp_le_exp.mpr (by
    linarith only [ht.2.2.2.1,hz.2.2.2.1,T_antitone hs hst]))

theorem price_region : ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → PriceRegion t s := by
  have h₁ : (0:ℝ) < 325 := by norm_num
  have h₂ : (0:ℝ) < 330 := by norm_num
  have h₃ : (0:ℝ) < 340 := by norm_num
  have h₄ : (0:ℝ) < 350 := by norm_num
  have h₅ : (0:ℝ) < 360 := by norm_num
  have h₆ : (0:ℝ) < 375 := by norm_num
  filter_upwards [eventually_prefix CutoffRange.eventually,earlier_distance 325 h₁,
    radius_bounds h₃,radius_bounds h₅,radius_bounds (by norm_num : (0:ℝ)<351),
    radius_order h₁ (by norm_num : (325:ℝ)<330) 8,
    radius_order h₂ (by norm_num : (330:ℝ)<340) 8,
    radius_order h₃ (by norm_num : (340:ℝ)<350) 8,
    radius_order h₄ (by norm_num : (350:ℝ)<351) 8,
    radius_order h₄ (by norm_num : (350:ℝ)<360) 8,
    radius_order h₅ (by norm_num : (360:ℝ)<365) 8,
    radius_order h₅ (by norm_num : (360:ℝ)<375) 8,
    Temperature.radius_lt (by norm_num : (0:ℝ)<363) (by norm_num : (363:ℝ)<365),
    Temperature.radius_lt h₆ (by norm_num : (375:ℝ)<385),
    Temperature.radius_lt h₆ (by norm_num : (375:ℝ)<395)]
    with t ht hx h3 h5 hp h12 h23 h34 h4p h45 h56 h57 hl hr hd s hs
  have h := ht s ⟨hs.1,hs.2.1⟩
  have hm := hx s hs.1 hs.2.1
  have h30 := h3.1
  have h50 := h5.1
  have hp0 := hp.1
  refine ⟨h,?_,?_,?_,?_,?_,?_,hm,?_,?_,hl,?_,hd.le,hr,?_,?_⟩
  all_goals try unfold priorRadius markSpan
  all_goals try unfold priorRadius
  all_goals try unfold markSpan
  all_goals try omega
  intro z hz
  obtain ⟨hf,hg⟩ := bin_cover h
  refine ⟨(threshold_pos h.pos).le,by omega,by omega,hf,hg,?_,?_⟩ <;> rw [sub_zero] <;> omega

end
end IsingLattice.Thermal.Physical
