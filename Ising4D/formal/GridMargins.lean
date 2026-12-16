import Ising4D.formal.GridTransmission
import Ising4D.formal.GridSmall

/-!
# Uniform transmission including the one-step bond margins

Increase the inner radius by one and decrease the outer radius by one.
At large logarithmic scales this keeps half the original gap and half
the allowed logarithmic displacement. Bounded scales are treated by a
separate row estimate, with a constant independent of the terminal.
-/

namespace IsingLattice.Grid

noncomputable section

open Real Filter PalmEstimate
open scoped Classical Topology

variable {m n M : ℕ} {c₂ ε A c₀ C₀ : ℝ}

theorem logGap_pos (hm : 1 ≤ m) (hM : m < M) : 0 < logGap m M := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hM' : (m:ℝ) < M := by exact_mod_cast hM
  exact lt_min (sub_pos.mpr (log_lt_log (zero_lt_one.trans_le hm') hM'))
    (half_pos (log_pos (hm'.trans_lt hM')))

theorem margin_log (hm : 1 ≤ m) (hM : m < M) :
    log M - log 2 ≤ log ((M-1:ℕ):ℝ) ∧ log ((m+1:ℕ):ℝ) ≤ log m + log 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hM' : (0:ℝ) < M := by exact_mod_cast hm.trans hM.le
  have hM'' : (0:ℝ) < (M-1:ℕ) := by exact_mod_cast (by omega : 0 < M-1)
  constructor
  · have he : (M:ℝ) ≤ ((M-1:ℕ):ℝ)*2 := by exact_mod_cast (by omega : M ≤ (M-1)*2)
    have hl := log_le_log hM' he
    rw [log_mul hM''.ne' (by norm_num)] at hl
    linarith only [hl]
  · have he : ((m+1:ℕ):ℝ) ≤ (m:ℝ)*2 := by exact_mod_cast (by omega : m+1 ≤ m*2)
    have hl := log_le_log (by positivity) he
    rwa [log_mul hm'.ne' (by norm_num)] at hl

theorem margin_room (hm : 1 ≤ m) (hM : m < M) (hc₂ : 0 < c₂)
    (h₁ : 4 * log 2 ≤ logGap m M) (h₂ : 2 * log 2 ≤ c₂ * logGap m M)
    (hn : c₂ * logGap m M ≤ log M - log (1+(n:ℝ))) :
    m+1 < M-1 ∧
    logGap m M / 2 ≤ logGap (m+1) (M-1) ∧
    c₂/2 * logGap (m+1) (M-1) ≤ log ((M-1:ℕ):ℝ) - log (1+(n:ℝ)) := by
  obtain ⟨hs,hl⟩ := margin_log hm hM
  have hu : logGap m M ≤ log M - log m := min_le_left _ _
  have hv : logGap m M ≤ log M/2 := min_le_right _ _
  have hw : logGap m M / 2 ≤ logGap (m+1) (M-1) := by
    apply le_min
    · linarith only [hs,hl,hu,h₁]
    · linarith only [hs,hv,h₁,logGap_pos hm hM]
  have hp := (half_pos (logGap_pos hm hM)).trans_le hw
  have hleft : logGap (m+1) (M-1) ≤ log ((M-1:ℕ):ℝ) - log ((m+1:ℕ):ℝ) :=
    min_le_left _ _
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hM' : (0:ℝ) < (M-1:ℕ) := by exact_mod_cast (by omega : 0 < M-1)
  have he := (log_lt_log_iff (by positivity) hM').mp (sub_pos.mp (hp.trans_le hleft))
  refine ⟨Nat.cast_lt.mp he,hw,?_⟩
  have h₃ := log_le_log hM' (Nat.cast_le.mpr (Nat.sub_le M 1))
  have h₄ := log_le_log hm' (Nat.cast_le.mpr (Nat.le_succ m))
  have hf : logGap (m+1) (M-1) ≤ logGap m M := by
    unfold logGap
    exact min_le_min (sub_le_sub h₃ h₄) (div_le_div_of_nonneg_right h₃ (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left hf hc₂.le,h₂,hn,hs]

def marginRate (c₂ : ℝ) : ℝ := movedRate (c₂/2) * ((1:ℝ)/2)^((1:ℝ)/4)

theorem marginRate_pos (hc₂ : 0 < c₂) : 0 < marginRate c₂ :=
  mul_pos (movedRate_pos (half_pos hc₂)) (by positivity)

theorem margin_decay (hm : 1 ≤ m) (hM : m < M) (hc₂ : 0 < c₂)
    (h : logGap m M / 2 ≤ logGap (m+1) (M-1)) :
    exp (-(movedRate (c₂/2)*(logGap (m+1) (M-1))^((1:ℝ)/4))) ≤
      exp (-(marginRate c₂*(logGap m M)^((1:ℝ)/4))) := by
  rw [exp_le_exp,neg_le_neg_iff,marginRate,mul_assoc,
    ← mul_rpow (by norm_num : 0 ≤ (1:ℝ)/2) (logGap_pos hm hM).le,
    one_div,inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (half_pos (logGap_pos hm hM)).le h (by norm_num))
    (movedRate_pos (half_pos hc₂)).le

theorem margin_threshold (hA : 0 < A) (hε : 0 < ε) (hc₂ : 0 < c₂) (J₀ : ℝ) :
    ∃ J : ℝ, 0 ≤ J ∧ J₀ + log 2 ≤ J ∧
      ∀ {m M : ℕ}, J ≤ log M → (log M)^ε ≤ A*logGap m M →
        4 * log 2 ≤ logGap m M ∧ 2 * log 2 ≤ c₂ * logGap m M := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hε).eventually
    (eventually_ge_atTop (A * max (4*log 2) (2*log 2/c₂))))
  refine ⟨max J (max 0 (J₀+log 2)),(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),?_⟩
  intro m M hj hg
  obtain ⟨hu,hv⟩ := max_le_iff.mp
    (le_of_mul_le_mul_left ((hJ _ ((le_max_left _ _).trans hj)).trans hg) hA)
  exact ⟨hu,(div_le_iff₀ hc₂).mp hv |>.trans_eq (mul_comm _ _)⟩

/-- Common comparison for all integer scales. Both margins are
enlarged before specifying the profiles or the observations. -/
theorem transmission_all (hA : 0 < A) (hε : 0 < ε) (hc : 0 < c₀)
    (hC : 0 ≤ C₀) (hc₂ : 0 < c₂) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ {m n M : ℕ} (o : Site) (h : Site → ℝ),
      1 ≤ m → m < M → (M:ℝ) ≤ rho₂ t → (log M)^ε ≤ A*logGap m M →
      c₂ * logGap m M ≤ log M - log (1+(n:ℝ)) →
      Admissible (betaC-t) o M c₀ C₀ h →
      Comparison (betaC-t) o h (m+1) n (M-1)
        (C * exp (-(marginRate c₂*(logGap m M)^((1:ℝ)/4)))) := by
  obtain ⟨J₀,h₀⟩ := transmission (show 0 < 2*A by positivity) hε hc hC (half_pos hc₂)
  obtain ⟨J,hJ,hJ',hroom⟩ := margin_threshold hA hε hc₂ J₀
  let R := ⌈exp J⌉₊
  let C := max 1 (2*localMass C₀ R * exp (marginRate c₂*J^((1:ℝ)/4)))
  have hC' : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC',?_⟩
  filter_upwards [h₀,self_mem_nhdsWithin,
      (eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t hcomp ht hβ m n M o h hm hM hρ hg hn ha
  have hM' := hm.trans hM.le
  have hp : (0:ℝ) < M := by exact_mod_cast hM'
  have hu := logGap_pos hm hM
  rcases le_total J (log M) with hj|hj
  · obtain ⟨hl,hr⟩ := hroom hj hg
    obtain ⟨he,hf,hg'⟩ := margin_room hm hM hc₂ hl hr hn
    have hx := (margin_log hm hM).1
    have hy : log ((M-1:ℕ):ℝ) ≤ log M :=
      log_le_log (by exact_mod_cast (by omega : 0 < M-1)) (Nat.cast_le.mpr (Nat.sub_le _ _))
    have hz : (log ((M-1:ℕ):ℝ))^ε ≤ 2*A*logGap (m+1) (M-1) := by
      refine (rpow_le_rpow (log_natCast_nonneg _) hy hε.le).trans (hg.trans ?_)
      linarith only [mul_le_mul_of_nonneg_left hf hA.le]
    have hc' := hcomp o h (show 1 ≤ m+1 by omega) he
      ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hρ) (by linarith only [hJ',hx,hj])
      hz hg' (ha.reduce (Nat.sub_le _ _))
    exact hc'.restrict le_rfl le_rfl le_rfl
      ((margin_decay hm hM hc₂ hf).trans (le_mul_of_one_le_left (exp_pos _).le hC'))
  · change 0 < t at ht
    have hγ : betaC/2 ≤ betaC-t := by linarith only [hβ]
    have hs := summable_of_lt_betaC ((half_pos critical_point_bounds.1).le.trans hγ)
      (sub_lt_self _ ht)
    have hR : M ≤ R := Nat.cast_le.mp (((log_le_iff_le_exp hp).mp hj).trans
      (Nat.le_ceil _))
    have hn' := (moved_gap hc₂ hm hM hn).1
    have hs' := ha.small hγ hs hC (show m+1 ≤ M by omega) (show n ≤ M by omega)
      hM' hR (M-1)
    apply hs'.restrict le_rfl le_rfl le_rfl
    have hd : logGap m M ≤ J := (min_le_right _ _).trans (by linarith only [hj,hJ])
    have hv := mul_le_mul_of_nonneg_left
      (rpow_le_rpow hu.le hd (by norm_num : 0 ≤ (1:ℝ)/4)) (marginRate_pos hc₂).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    rw [mul_assoc,← exp_add]
    exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (localMass_pos _ _).le)
      (one_le_exp_iff.mpr (by linarith only [hv]))

end
end IsingLattice.Grid
