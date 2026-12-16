import Ising4D.formal.GridTerminal

/-!
# Uniform finite transmission at the paper's logarithmic gap

The exterior root need not lie within the inner observation. We
enlarge only the comparison region to cover it, then restrict the
test. Every graph depletion and the fixed terminal weights remain
unchanged. No critical spin estimate is an external hypothesis.
-/

namespace IsingLattice.Grid

noncomputable section

open Real Filter PalmEstimate Thermal
open scoped Classical Topology

variable {t c₂ A ε c₀ C₀ : ℝ} {m n M : ℕ}

def rho₂ (t : ℝ) : ℝ := 1 / (√t * (T t)^4)

theorem cutoff_eventually (a : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ M : ℕ, 1 ≤ M → (M:ℝ) ≤ a*rho₂ t → Cutoff t M := by
  have hc := criticalIR_pos
  filter_upwards [self_mem_nhdsWithin,
    T_atTop.eventually_ge_atTop 1,
    T_atTop.eventually (eventually_gt_atTop (3856*criticalIR*64^2*a^2))]
    with t ht hT hlarge M hM h
  change 0 < t at ht
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have ht' := zero_lt_one.trans_le hT
  rw [rho₂,mul_one_div] at h
  have hx := (le_div_iff₀ (by positivity)).mp h
  have h₂ := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow,mul_pow,sq_sqrt ht.le,← pow_mul,show (4:ℕ)*2 = 8 by decide] at h₂
  have h₃ : (32*((M:ℝ)+1))^2 ≤ 64^2 * (M:ℝ)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3856*criticalIR*64^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ 3856*criticalIR*t*(T t)^8 by positivity)
  have h₆ := hlarge.trans_le (le_self_pow₀ hT (by decide : 8 ≠ 0))
  unfold Cutoff
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (T t)^8)
  linarith only [h₄,h₅,h₆]

theorem moved_gap (hc₂ : 0 < c₂) (hm : 1 ≤ m) (hM : m < M)
    (hn : c₂ * logGap m M ≤ log M - log (1+(n:ℝ))) :
    max m n < M ∧ min 1 c₂ * logGap m M ≤ logGap (max m n) M := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  have hM' : (m:ℝ) < M := by exact_mod_cast hM
  have hM₀ := hm₀.trans hM'
  have hg : 0 < logGap m M :=
    lt_min (sub_pos.mpr (log_lt_log hm₀ hM'))
      (half_pos (log_pos (hm'.trans_lt hM')))
  have hn' := lt_of_lt_of_le (mul_pos hc₂ hg) hn
  have hnM := (log_lt_log_iff (by positivity) hM₀).mp (sub_pos.mp hn')
  have hnM' : (n:ℝ) < M := by linarith only [hnM]
  have hu := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) c₂) hg.le
  rw [one_mul] at hu
  refine ⟨max_lt hM (Nat.cast_lt.mp hnM'),le_min ?_ (hu.trans (min_le_right _ _))⟩
  rcases le_total n m with he|he
  · rw [max_eq_left he]
    exact hu.trans (min_le_left _ _)
  · rw [max_eq_right he]
    have hv := log_le_log (hm₀.trans_le (Nat.cast_le.mpr he))
      (le_add_of_nonneg_left zero_le_one)
    exact ((mul_le_mul_of_nonneg_right (min_le_right 1 c₂) hg.le).trans hn).trans
      (sub_le_sub_left hv _)

def movedRate (c₂ : ℝ) : ℝ := decayRate * (min 1 c₂)^((1:ℝ)/4)

theorem movedRate_pos (hc₂ : 0 < c₂) : 0 < movedRate c₂ :=
  mul_pos decayRate_pos (rpow_pos_of_pos (lt_min zero_lt_one hc₂) _)

/-- A common threshold in log M for the three terminal classes,
arbitrary displacements with residual logarithmic room, all reduced
graphs, and all signed joint tests. -/
theorem transmission_cutoff (hA : 0 < A) (hε : 0 < ε) (hc : 0 < c₀)
    (hC : 0 ≤ C₀) (hc₂ : 0 < c₂) :
    ∃ J₀ : ℝ, ∀ {m n M : ℕ} {t : ℝ} (o : Site) (h : Site → ℝ),
      0 < t → t ≤ betaC/2 → Cutoff t M →
      1 ≤ m → m < M → J₀ ≤ log M → (log M)^ε ≤ A*logGap m M →
      c₂ * logGap m M ≤ log M - log (1+(n:ℝ)) →
      Admissible (betaC-t) o M c₀ C₀ h →
      Comparison (betaC-t) o h m n M (exp (-(movedRate c₂*(logGap m M)^((1:ℝ)/4)))) := by
  have h₀ := lt_min zero_lt_one hc₂
  obtain ⟨J₀,hJ⟩ := admissible_gap (div_pos hA h₀) hε hc hC
  refine ⟨J₀,?_⟩
  intro m n M t o h ht ht' hcut hm hM hj hg hn ha
  obtain ⟨hN,hgap⟩ := moved_gap hc₂ hm hM hn
  have hw : (log M)^ε ≤ A / min 1 c₂ * logGap (max m n) M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₀]
    exact (mul_le_mul_of_nonneg_right hg h₀.le).trans
      ((by ring : A * logGap m M * min 1 c₂ = A * (min 1 c₂ * logGap m M)).trans_le
        (mul_le_mul_of_nonneg_left hgap hA.le))
  have he := hJ o h ht ht' hcut (hm.trans (le_max_left _ _)) hN hj hw ha
  apply he.restrict (le_max_left _ _) (le_max_right _ _) le_rfl
  have hδ : 0 ≤ logGap m M := by
    have hm' := (show (0:ℝ) < m by exact_mod_cast hm)
    exact le_min (sub_nonneg.mpr (log_le_log hm' (Nat.cast_le.mpr hM.le)))
      (div_nonneg (log_natCast_nonneg _) (by norm_num))
  have hu := rpow_le_rpow (mul_nonneg h₀.le hδ) hgap (by norm_num : 0 ≤ (1:ℝ)/4)
  rw [mul_rpow h₀.le hδ] at hu
  rw [logPrice,movedRate,exp_le_exp,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu decayRate_pos.le

/-- The near-critical range M ≤ ρ₂(t). The volume limit inside
Comparison is taken after fixing temperature and the observation
scales, uniformly over roots, graph changes and tests. -/
theorem transmission (hA : 0 < A) (hε : 0 < ε) (hc : 0 < c₀)
    (hC : 0 ≤ C₀) (hc₂ : 0 < c₂) :
    ∃ J₀ : ℝ, ∀ᶠ t in 𝓝[>] 0, ∀ {m n M : ℕ} (o : Site) (h : Site → ℝ),
      1 ≤ m → m < M → (M:ℝ) ≤ rho₂ t →
      J₀ ≤ log M → (log M)^ε ≤ A*logGap m M →
      c₂ * logGap m M ≤ log M - log (1+(n:ℝ)) →
      Admissible (betaC-t) o M c₀ C₀ h →
      Comparison (betaC-t) o h m n M (exp (-(movedRate c₂*(logGap m M)^((1:ℝ)/4)))) := by
  obtain ⟨J₀,hJ⟩ := transmission_cutoff hA hε hc hC hc₂
  refine ⟨J₀,?_⟩
  filter_upwards [cutoff_eventually 1,self_mem_nhdsWithin,
      (eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t ht ht' hβ m n M o h hm hM hi
  exact hJ o h ht' hβ (ht M (hm.trans hM.le) (by rwa [one_mul])) hm hM

end
end IsingLattice.Grid
