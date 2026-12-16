import Ising4D.formal.PhysicalStep

/-!
# The spatial slope fixes the temperature window

One positive finite limit B(t)/T(t) suffices to put adjacent sample
temperatures inside a common comparison window. No exponent or rate
of convergence of that ratio is used.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Real
open scoped Topology

variable {i : ℕ} {C b t s : ℝ}

def pivotConstant := (8 * (betaC/2))^4 / 4

theorem pivotConstant_pos : 0 < pivotConstant := by
  have := critical_point_bounds.1
  unfold pivotConstant
  positivity

theorem valid_spin : ∀ᶠ t in 𝓝[>] (0:ℝ),
    0 < B t ∧ 0 < V t ∧ 0 ≤ U t ∧ U t ≤ 4 ∧ pivotConstant * V t ^ 4 ≤ U t := by
  filter_upwards [PalmEstimate.g_bubble_upper,
    PalmEstimate.bubble_atTop.eventually (eventually_gt_atTop 0),self_mem_nhdsWithin,
    (eventually_lt_nhds (half_pos critical_point_bounds.1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with t h hp ht hc
  have hγ := half_pos critical_point_bounds.1
  have hβ : betaC / 2 ≤ betaC-t := by linarith only [hc]
  have hb := hγ.le.trans hβ
  have hs := sub_lt_self betaC (show 0 < t from ht)
  exact ⟨hp,q_pos hb (summable_of_lt_betaC hb hs),mul_nonneg hp.le h.1,by
    rw [U,mul_comm]
    exact (le_div_iff₀ hp).mp h.2, flow_pivotal hγ hβ hs⟩

theorem slope_bounds (hb : 0 < b) (h : Tendsto bubbleRatio (𝓝[>] 0) (𝓝 b)) :
    ∀ᶠ i in atTop, 9/10*b*T (sample i) ≤ B (sample i) ∧
      B (sample i) ≤ 11/10*b*T (sample i) := by
  refine sample_limit.eventually (show ∀ᶠ t in 𝓝[>] 0,
    9/10*b*T t ≤ B t ∧ B t ≤ 11/10*b*T t from ?_)
  filter_upwards [h.eventually_const_lt (show 9/10*b < b by linarith),
    h.eventually_lt_const (show b < 11/10*b by linarith),
    T_atTop.eventually (eventually_gt_atTop 0)] with t h₁ h₂ ht
  exact ⟨(le_div_iff₀ ht).mp h₁.le,(div_le_iff₀ ht).mp h₂.le⟩

theorem windows (hb : 0 < b) (h : Tendsto bubbleRatio (𝓝[>] 0) (𝓝 b)) :
    ∀ᶠ i in atTop, ∀ s ∈ Set.Icc (sample (i+1)) (sample i), Window (sample i) s := by
  have hw := slope_bounds hb h
  filter_upwards [sample_level,(tendsto_add_atTop_nat 1).eventually sample_level,
    hw,(tendsto_add_atTop_nat 1).eventually hw, (eventually_ge_atTop 1),
    tick_top.eventually_le_const (show (0:ℝ) < 1/150 by norm_num),
    (T_atTop.comp sample_limit).eventually (eventually_ge_atTop 0)]
      with i h₁ h₂ hu hv hi hsmall ht s hs
  have ht' : 0 ≤ T (sample i) := ht
  have hp : 0 < B (sample i) := by rw [h₁.2.2]; positivity
  have hchange : B (sample (i+1)) / B (sample i) - 1 ≤ 1/10 :=
    (change_size hi h₁ h₂).2.trans (by linarith only [hsmall])
  have hratio := (div_le_iff₀ hp).mp (show B (sample (i+1)) / B (sample i) ≤ 11/10 by
    linarith only [hchange])
  refine ⟨h₂.1.trans_le hs.1,hs.2,(T_antitone h₂.1 hs.1).trans ?_⟩
  apply le_of_mul_le_mul_left _ hb
  linarith only [hratio,hu.2,hv.1,mul_nonneg hb.le ht']

/-- Every field is derived below from the physical spin facts, the
positive slope and the two identified model comparisons. -/
structure Ready (C : ℝ) (i : ℕ) : Prop where
  index : 1 ≤ i
  lvl : Level i (sample i)
  next : Level (i+1) (sample (i+1))
  ord : sample (i+1) ≤ sample i
  small : tick i ≤ 1/180
  Bpos : 0 < B (sample i)
  Vpos : 0 < V (sample i)
  nonneg : 0 ≤ U (sample i)
  bound : U (sample i) ≤ 4
  pivot : pivotConstant * V (sample i) ^ 4 ≤ U (sample i)
  comp : ∀ s ∈ Set.Icc (sample (i+1)) (sample i), Step C (sample i) s

theorem ready (hb : 0 < b) (h : Tendsto bubbleRatio (𝓝[>] 0) (𝓝 b))
    (hc : Comparisons) : ∃ C, 0 ≤ C ∧ ∀ᶠ i in atTop, Ready C i := by
  obtain ⟨C,hC,hc⟩ := hc
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1,sample_level,
    (tendsto_add_atTop_nat 1).eventually sample_level,sample_drop,
    tick_top.eventually_le_const (show (0:ℝ) < 1/180 by norm_num),
    sample_limit.eventually valid_spin,sample_limit.eventually hc,windows hb h]
    with i hi h₁ h₂ hd ht hr hp hw
  exact ⟨hi,h₁,h₂,hd.le,ht,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2,
    fun s hs => hp s (hw s hs)⟩

theorem Ready.bounds (h : Ready C i) : 4*tick i ≤ change i ∧ change i ≤ 15*tick i :=
  change_size h.index h.lvl h.next

theorem Ready.pos (h : Ready C i) : 0 < change i :=
  (mul_pos (by norm_num) (tick_pos h.index)).trans_le h.bounds.1

theorem Ready.contract (h : Ready C i) : 3*change i*U (sample i) ≤ 1 := by
  linarith only [h.bounds.2,h.small,mul_le_mul_of_nonneg_left h.bound h.pos.le]

theorem Ready.size (h : Ready C i) (hs : s ∈ Set.Icc (sample (i+1)) (sample i)) :
    0 ≤ inc (sample i) s ∧ inc (sample i) s ≤ 15*tick i :=
  ⟨(inc_bounds h.lvl h.next hs.1 hs.2).1,
    (inc_bounds h.lvl h.next hs.1 hs.2).2.trans h.bounds.2⟩

theorem Ready.next_mem (h : Ready C i) : sample (i+1) ∈ Set.Icc (sample (i+1)) (sample i) :=
  ⟨le_rfl,h.ord⟩

end
end IsingLattice.Thermal.Physical
