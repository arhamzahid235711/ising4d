import Ising4D.formal.PinBetween
import Ising4D.formal.RatePins
import Ising4D.formal.PinShort

/-!
# A remote pin over a thin boundary layer

Eligibility supplies a lower bound only at the named pin. The
gradient comparison on the smaller box controls the entire pinned
row there. This permits an ordinary infrared estimate on the thin
boundary layer with no inverse pin mass in the final bound.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Finset Charges Narrow PalmEstimate Grid
open scoped Classical Topology

variable {γ η H I J : ℝ} {l L N : ℕ} {x a b : Site}

theorem pin_near_offset {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ x : Site,
      eligible (betaC-s) (threshold s) (radius c t) (farRadius s) x →
      ∃ H η, η ≤ 1 ∧
        UniformTerminal (betaC-s) 0 (radius d t) (fixedWeight (betaC-s) 0 x) H η := by
  obtain ⟨J₀,hJ⟩ := fit (div_pos (show (0:ℝ)<2 by norm_num) (sub_pos.mpr hcd))
    (show (0:ℝ)<1/100 by norm_num) (le_refl (16:ℝ)) 0 0
  filter_upwards [CutoffRange.eventually,radius_bounds (hc.trans hcd),
      Temperature.radius_lt hc hcd,Temperature.radius_gap_le hc hcd,
      (radius_log_top hc).eventually_ge_atTop J₀,
      (radius_log_top hc).eventually_ge_atTop gradientCost,
      threshold_price hc zero_lt_one] with t ht hd hr hg hj hu he s h x hx
  let M := radius c t
  let D := 2^order (logGap (radius d t) M)
  have hp : 0 < M := Nat.zero_lt_of_lt hr
  have hγ : betaC-s ∈ Set.Icc 0 betaC :=
    ⟨sub_nonneg.mpr (h.2.1.trans ht.2.1.le),sub_le_self _ h.1.le⟩
  have hl := (by decide : 1 ≤ 2).trans hd.1
  obtain ⟨_,hk,hlog,hsep,_,hD,_⟩ := hJ hl hr hj hg
  have hD' : 2 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) ((by decide : 1 ≤ 5).trans hk)
  have hDM : D^2 * radius d t ≤ M := by
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < D)
      (show 2 ≤ 8*order (logGap (radius d t) M)^3+2 by omega))
        (le_max_left _ 0)).trans hsep
  have hG : gradientCost / (1:ℝ) / D ≤ 1 := by
    rw [div_one,div_le_one (by exact_mod_cast (show 0 < D by omega))]
    have h1 : 1 ≤ log (2+(M:ℝ)) := le_trans (by norm_num : (1:ℝ)≤16) hlog
    exact hu.trans ((log_le_log (by exact_mod_cast hp : 0 < (M:ℝ))
      (le_add_of_nonneg_left zero_le_two)).trans ((Real.self_le_rpow_of_one_le h1
      (by norm_num : (1:ℝ) ≤ 16)).trans hD))
  have hy : M ≤ maxRadius x := (lt_of_not_ge (fun hy =>
    (mem_sdiff.mp hx.1).2 (maxRadius_le.mp hy))).le
  have hv : (1:ℝ) ≤ G (betaC-s) x * (1+(maxRadius x:ℝ))^2 * log (2+(maxRadius x:ℝ))^(16:ℝ) := by
    refine (he s h).trans (mul_le_mul hx.2 ?_
      (Real.rpow_nonneg (by linarith only [hlog] : 0 ≤ log (2+(radius c t:ℝ))) _)
      (mul_nonneg (G_nonneg hγ.1 _) (sq_nonneg _)))
    exact Real.rpow_le_rpow (by linarith only [hlog]) (log_le_log (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hy) _)) (by norm_num)
  refine ⟨0,1,le_rfl,UniformTerminal.far hγ zero_lt_one (by norm_num : (0:ℝ) ≤ 16)
    hlog ?_ ?_ hD' hD hDM hp hG le_rfl⟩
  · rwa [sub_zero]
  · rwa [sub_zero]

theorem pin_near :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ x : Site,
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x →
      ∃ H η, η ≤ 1 ∧
        UniformTerminal (betaC-s) 0 (radius 390 t) (fixedWeight (betaC-s) 0 x) H η :=
  pin_near_offset (by norm_num) (by norm_num)

theorem pin_row_two (hγ : 0 ≤ γ) (hη : η ≤ 1)
    (hx : UniformTerminal γ 0 L (fixedWeight γ 0 x) H η) (v : Site) (hv : maxRadius v ≤ L) :
    G γ (v-x) / G γ x ≤ 2 := by
  obtain ⟨f,hf,he⟩ := hx
  have h₁ : maxRadius (v-0) ≤ L := by rwa [sub_zero]
  have h₂ := (hf.mass v h₁).unique (fixedWeight_row γ 0 x v)
  rw [sub_zero,← neg_sub v x,G_neg hγ] at h₂
  have h₃ := (abs_le.mp (hf.variation v h₁)).2
  linarith only [h₂,h₃,hη,he]

theorem fringe_bound (q : RootBound γ J) (hir : InfraredMajorant γ I)
    (ha : l1 a ≤ 1) (hb : l1 b ≤ 1) (hη : η ≤ 1)
    (hx : UniformTerminal γ 0 L (fixedWeight γ 0 x) H η)
    (hl : 0 < l) (hN : N ≤ l) (hL : l+N ≤ L) (S : Finset Site) :
    pinFringe γ x a b l N S ≤ (2000*(J*I)^2)*(N/(l:ℝ)) := by
  let V := (beyond S l).filter (fun v => maxRadius v ≤ l+N)
  have hV : V ⊆ radialBand l (l+N) := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨maxRadius_le.mp h₂,fun he =>
      not_le_of_gt (mem_filter.mp h₁).2 (maxRadius_le.mpr he)⟩
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  have hu (v) (hv : v ∈ V) : rawShift γ x a b v ≤ (J*(I/(l:ℝ)^2))^2*2 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
    have hr : (l:ℝ) ≤ 1+(maxRadius v:ℝ) :=
      (Nat.cast_le.mpr (mem_filter.mp h₁).2.le).trans (le_add_of_nonneg_left zero_le_one)
    have h₃ : G γ v ≤ I/(l:ℝ)^2 := (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hr 2)
        (G_nonneg q.temp.le v)).trans (hir v))
    have h₄ := mul_le_mul_of_nonneg_left h₃ q.pos.le
    have h₅ := (q.upper ha v).trans h₄
    rw [rawShift,sq (J*_)]
    exact mul_le_mul (mul_le_mul h₅ ((q.upper hb v).trans h₄) (G_nonneg q.temp.le _)
      ((G_nonneg q.temp.le _).trans h₅)) (pin_row_two q.temp.le hη hx v (h₂.trans hL))
      (div_nonneg (G_nonneg q.temp.le _) (G_nonneg q.temp.le _))
      (mul_self_nonneg _)
  rw [pinFringe,← sum_filter]
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hV)).trans
    (band_card hl hN)) (by positivity : 0 ≤ (J*(I/(l:ℝ)^2))^2*2)).trans_eq ?_
  field_simp
  ring

theorem pin_fringe :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ x a b : Site,
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x →
      l1 a ≤ 1 → l1 b ≤ 1 → ∀ S : Finset Site,
      pinFringe (betaC-s) x a b (radius 400 t) (rounded (T t/10)) S ≤ 1/T t^11 := by
  let J := rootCost (betaC/2)
  let C := 2000*(J*irCost)^2
  have hr := Rapid.short_to_radius (by norm_num : (5:ℝ) ≤ 10) (by norm_num : (0:ℝ) < 400)
  have hc := (Poly.const (show 0 ≤ C by unfold C; positivity)).mul_rapid hr
  filter_upwards [pin_near,hc 11,short_order_radius (by norm_num : (5:ℝ) ≤ 10)
      (by norm_num : (0:ℝ) < 400) 1,radius_order (by norm_num : (0:ℝ) < 390)
      (by norm_num : (390:ℝ) < 400) 2,radius_bounds (by norm_num : (0:ℝ) < 400),
      CutoffRange.eventually,(eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t h h₁ h₂ h₃ h₄ ht hβ s hs x a b he ha hb S
  obtain ⟨H,η,hη,hx⟩ := h s hs x he
  have h₅ : betaC/2 ≤ betaC-s := by linarith only [hs.2.1,hβ]
  have q := root_bound (half_pos critical_point_bounds.1) h₅
  have hir := Sliding.infrared_at q.temp.le (sub_le_self _ hs.1.le)
  have hl := h₄.1
  rw [one_mul] at h₂
  exact (fringe_bound q hir ha hb hη hx (by omega) h₂ (by omega) S).trans
    ((le_div_iff₀ (pow_pos ht.pos 11)).mpr h₁.2)

end
end IsingLattice.Thermal.Physical
