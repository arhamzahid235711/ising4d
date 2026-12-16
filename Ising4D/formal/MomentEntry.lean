import Ising4D.formal.EndpointTail
import Ising4D.formal.LatticeCollar

/-!
# Entering a bounded range for the sixteenth moment

Write h = m₂ + 1/4. Counting lattice sites gives χ ≤ 10368 h²,
without an infrared bound. If M₁₆ stayed above K χ h⁸, the assumed
one-sided derivative comparison below would make M₁₆ / χ⁴
nonincreasing. The counting bound then forces χ to remain bounded,
contradicting its divergence. This argument needs no initial estimate
on the size of the normalized moment at a prescribed temperature.
-/

namespace IsingLattice.Endpoint
noncomputable section
open Filter Finset
open scoped Topology

variable {β α K : ℝ}

def radiusSq (x : Site) : ℝ := ∑ j : Fin 4, (x j : ℝ)^2

theorem radiusSq_sum (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β)) :
    HasSum (fun x => radiusSq x * G β x) (4 * axialMoment i 2 β) := by
  have h (j : Fin 4) (_ : j ∈ univ) :
      HasSum (fun x => coordinatePower j 2 x * G β x) (axialMoment i 2 β) := by
    rw [axialMoment_relabel hβ i j]
    exact (axialMoment_summable hβ hs j 2).hasSum
  have hh := hasSum_sum (s := univ) (f := fun j x => coordinatePower j 2 x * G β x) h
  simpa [radiusSq,coordinatePower,sum_mul] using hh

theorem radiusSq_outside {x : Site} {r : ℕ} (hx : x ∉ box r) :
    ((r:ℝ)+1)^2 ≤ radiusSq x := by
  have h : ∃ j, r < (x j).natAbs := by
    by_contra! h
    exact hx (maxRadius_le.mp (Finset.sup_le fun j _ => h j))
  obtain ⟨j,hj⟩ := h
  have hh : (r:ℝ)+1 ≤ |(x j : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_natAbs]
    exact_mod_cast hj
  have hl := pow_le_pow_left₀ (by positivity) hh 2
  rw [sq_abs] at hl
  exact hl.trans (single_le_sum (f := fun k => (x k : ℝ)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j))

theorem count_split {A : ℝ} (hA : 0 ≤ A) {r : ℕ} (hr : A ≤ ((r:ℝ)+1)^2)
    (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β)) :
    A * chi β ≤ A * ((box r).card:ℝ) + 4 * axialMoment i 2 β := by
  let f := fun x => if x ∈ box r then (1:ℝ) else 0
  have hzero (x) (hx : x ∉ box r) : f x = 0 := if_neg hx
  have hsum : ∑' x, f x = ((box r).card:ℝ) := by
    rw [tsum_eq_sum hzero, sum_congr rfl (g := fun _ => (1:ℝ)) (fun x hx => if_pos hx)]
    simp
  have hf := ((summable_of_ne_finset_zero hzero).hasSum).mul_left A
  rw [hsum] at hf
  have hh := hf.add (radiusSq_sum i hβ hs)
  have hterm (x : Site) : A * G β x ≤ A * f x + radiusSq x * G β x := by
    by_cases hx : x ∈ box r
    · rw [show f x = 1 from if_pos hx, mul_one]
      exact (mul_le_of_le_one_right hA (G_le_one hβ x)).trans
        (le_add_of_nonneg_right (mul_nonneg
          (sum_nonneg fun _ _ => sq_nonneg _) (G_nonneg hβ _)))
    · rw [hzero _ hx,mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right (hr.trans (radiusSq_outside hx)) (G_nonneg hβ _)
  exact hasSum_le hterm (hs.hasSum.mul_left A) hh

theorem chi_le_height (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) :
    chi β ≤ 10368 * (height i β)^2 := by
  let H := height i β
  let R := Real.sqrt (8 * H)
  let r := ⌊R⌋₊
  have h0 : 0 < H := height_pos i hβ hs
  have h1 : 1 ≤ R := Real.one_le_sqrt.mpr (by
    unfold H height
    linarith only [m2_pos hβ hs i])
  have hR : R^2 = 8*H := Real.sq_sqrt (by positivity)
  have hR0 := zero_le_one.trans h1
  have hr : 8 * H ≤ ((r:ℝ)+1)^2 := by
    rw [← hR]
    exact pow_le_pow_left₀ hR0 (Nat.lt_floor_add_one R).le _
  have hn : ((box r).card:ℝ) ≤ 5184 * H^2 := by
    rw [box_card]
    push_cast
    have hle : 2 * (r:ℝ) + 1 ≤ 3 * R := by
      unfold r
      linarith only [Nat.floor_le hR0,h1]
    refine (pow_le_pow_left₀ (by positivity) hle 4).trans_eq ?_
    rw [mul_pow, show R^4 = (R^2)^2 by ring, hR]
    ring
  have hc := chi_pos hβ.le hs
  have he : axialMoment i 2 β ≤ H * chi β := by
    apply (div_le_iff₀ hc).mp
    exact le_add_of_nonneg_right (by norm_num)
  have h := count_split (by positivity) hr i hβ.le hs
  apply (mul_le_mul_left h0).mp
  change H * chi β ≤ H * (10368 * H^2)
  linarith only [h,he,mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 8 * H)]

def m16 (i : Fin 4) (β : ℝ) : ℝ := axialMoment i 16 β / chi β

def end16 (i : Fin 4) (β : ℝ) : ℝ := conditionedEndpoint β (coordinatePower i 16)

def threshold (i : Fin 4) (K β : ℝ) : ℝ := K * chi β * height i β ^ 8

def driftScale (β : ℝ) := 8 * (chi β)^2 * q β

def growthTest (i : Fin 4) (β : ℝ) := axialMoment i 16 β / (chi β)^4

theorem driftScale_pos (hβ : 0 < β) (hs : Summable (G β)) : 0 < driftScale β :=
  mul_pos (endpoint_den_pos hβ.le hs) (q_pos hβ.le hs)

theorem mass16_hasDerivAt (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) :
    HasDerivAt (axialMoment i 16) (driftScale β * end16 i β) β := by
  have hq := q_pos hβ.le hs
  simpa only [driftScale,end16,conditionedEndpoint,mul_assoc,mul_div_cancel₀ _ hq.ne'] using
    axialMoment_hasDerivAt hβ hs i 16

theorem growthTest_hasDerivAt (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) :
    HasDerivAt (growthTest i)
      (driftScale β / (chi β)^4 * (end16 i β - 4 * m16 i β)) β := by
  have hχ := chi_pos hβ.le hs
  have hd := (mass16_hasDerivAt i hβ hs).div
    ((chi_hasDerivAt_of_summable hβ hs).pow 4) (pow_pos hχ _).ne'
  apply hd.congr_deriv
  norm_num [m16,driftScale]
  field_simp
  ring

theorem growthTest_lower (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) (hK : 0 < K)
    (hh : threshold i K β ≤ axialMoment i 16 β) :
    K / 10368^4 * chi β ≤ growthTest i β := by
  have hχ := chi_pos hβ.le hs
  have hu := pow_le_pow_left₀ hχ.le (chi_le_height i hβ hs) 4
  rw [mul_pow, ← pow_mul] at hu
  rw [growthTest, le_div_iff₀ (pow_pos hχ _)]
  refine le_trans ?_ hh
  calc
    _ ≤ K / 10368^4 * chi β * ((10368:ℝ)^4 * (height i β)^(2*4)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by unfold threshold; ring

/-- Every terminal open interval contains a point below the threshold
provided the indicated derivative bound holds above it. -/
theorem exists_entry (i : Fin 4) (ha : 0 < α) (hc : α < betaC) (hK : 0 < K)
    (hupper : ∀ β ∈ Set.Ioo α betaC, threshold i K β < axialMoment i 16 β →
      end16 i β ≤ 4 * m16 i β) :
    ∃ b ∈ Set.Ioo α betaC, axialMoment i 16 b ≤ threshold i K b := by
  by_contra! h
  have hpos (b) (hb : b ∈ Set.Ioo α betaC) := ha.trans hb.1
  have hs (b) (hb : b ∈ Set.Ioo α betaC) := summable_of_lt_betaC (hpos b hb).le hb.2
  have hd (b) (hb : b ∈ Set.Ioo α betaC) := growthTest_hasDerivAt i (hpos b hb) (hs b hb)
  have hanti : AntitoneOn (growthTest i) (Set.Ioo α betaC) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd x hx').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (driftScale_pos (hpos x hx') (hs x hx')).le (by positivity))
        (sub_nonpos.mpr (hupper x hx' (h x hx')))
  obtain ⟨b,hb⟩ := Set.nonempty_Ioo.mpr hc
  have hp : (0:ℝ) < K / 10368^4 := by positivity
  have hlarge : ∀ᶠ x in 𝓝[<] betaC, growthTest i b / (K / 10368^4) < chi x :=
    critical_limits.1.eventually (eventually_gt_atTop _)
  obtain ⟨x,hx,hbx,hxc⟩ := (hlarge.and
    (((eventually_gt_nhds hb.2).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin)).exists
  have hx' : x ∈ Set.Ioo α betaC := ⟨hb.1.trans hbx,hxc⟩
  have hlo := growthTest_lower i (hpos x hx') (hs x hx') hK (h x hx').le
  have hhi := hanti hb hx' hbx.le
  exact (not_le_of_gt ((div_lt_iff₀ hp).mp hx)) (by rw [mul_comm]; exact hlo.trans hhi)

end
end IsingLattice.Endpoint
