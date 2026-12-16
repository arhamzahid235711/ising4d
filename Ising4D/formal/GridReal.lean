import Ising4D.formal.GridMargins
import Ising4D.formal.GridRules

/-!
# Real radii and the uniform price

The first mesh starts beyond ⌊r⌋+1 and the last mesh ends below
⌊N⌋−1. The lower bound on the logarithmic gap absorbs the rounding
losses once log N is large. A bounded range permits even coincident
integer parts, so no price depends on rounding conventions.
-/

namespace IsingLattice.Grid

noncomputable section

open Real Filter PalmEstimate
open scoped Classical Topology

def gap (r N : ℝ) : ℝ := min (log (N/r)) (log N/2)

variable {r N A ε c₀ C₀ c₂ : ℝ} {n : ℕ}

theorem gap_eq (hr : 2 ≤ r) (hN : r < N) :
    gap r N = min (log N - log r) (log N/2) := by
  rw [gap,log_div (by linarith) (by linarith)]

theorem gap_pos (hr : 2 ≤ r) (hN : r < N) : 0 < gap r N := by
  rw [gap_eq hr hN]
  exact lt_min (sub_pos.mpr (log_lt_log (by linarith) hN))
    (half_pos (log_pos (by linarith)))

theorem gap_shift (hr : 2 ≤ r) (hN : r < N) (hc₂ : 0 < c₂)
    (hn : c₂ * gap r N ≤ log (N / (1+(n:ℝ)))) :
    n ≤ ⌈N⌉₊ ∧ c₂ * gap r N ≤ log N - log (1+(n:ℝ)) := by
  have hp : 0 < N := by linarith
  rw [log_div hp.ne' (by positivity)] at hn
  have hu := (log_lt_log_iff (by positivity) hp).mp
    (sub_pos.mp ((mul_pos hc₂ (gap_pos hr hN)).trans_le hn))
  exact ⟨Nat.cast_le.mp ((show (n:ℝ) ≤ N by linarith only [hu]).trans (Nat.le_ceil _)),hn⟩

theorem real_room (hr : 2 ≤ r) (hN : r < N) (hc₂ : 0 < c₂)
    (h₁ : 4 * log 4 ≤ gap r N) (h₂ : 2 * log 4 ≤ c₂ * gap r N)
    (hn : c₂ * gap r N ≤ log N - log (1+(n:ℝ))) :
    ⌊r⌋₊+1 < ⌊N⌋₊-1 ∧
    log N - log 4 ≤ log ((⌊N⌋₊-1:ℕ):ℝ) ∧ log ((⌊N⌋₊-1:ℕ):ℝ) ≤ log N ∧
    gap r N / 2 ≤ logGap (⌊r⌋₊+1) (⌊N⌋₊-1) ∧
    c₂/2 * logGap (⌊r⌋₊+1) (⌊N⌋₊-1) ≤ log ((⌊N⌋₊-1:ℕ):ℝ) - log (1+(n:ℝ)) := by
  have hp : 0 < N := by linarith
  have hx : 0 < r := by linarith
  have hN' : 2 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hy : (0:ℝ) < (⌊N⌋₊-1:ℕ) := by exact_mod_cast (by omega : 0 < ⌊N⌋₊-1)
  have hl : log N - log 4 ≤ log ((⌊N⌋₊-1:ℕ):ℝ) := by
    have ht : ((⌊N⌋₊:ℕ):ℝ)+1 ≤ ((⌊N⌋₊-1:ℕ):ℝ)*4 := by
      exact_mod_cast (by omega : ⌊N⌋₊+1 ≤ (⌊N⌋₊-1)*4)
    have h := log_le_log hp ((Nat.lt_floor_add_one N).le.trans ht)
    rw [log_mul hy.ne' (by norm_num)] at h
    linarith only [h]
  have hu := log_le_log hy ((Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (Nat.floor_le hp.le))
  have hs : log ((⌊r⌋₊+1:ℕ):ℝ) ≤ log r + log 4 := by
    rw [← log_mul hx.ne' (by norm_num)]
    exact log_le_log (by positivity) (by push_cast; linarith only [hr,Nat.floor_le hx.le])
  have hk : log r ≤ log ((⌊r⌋₊+1:ℕ):ℝ) :=
    log_le_log hx (by push_cast; exact (Nat.lt_floor_add_one _).le)
  have hg := gap_pos hr hN
  rw [gap_eq hr hN] at *
  have ha := min_le_left (log N-log r) (log N/2)
  have hb := min_le_right (log N-log r) (log N/2)
  have hw : min (log N-log r) (log N/2) / 2 ≤ logGap (⌊r⌋₊+1) (⌊N⌋₊-1) := by
    refine le_min ?_ ?_
    · linarith only [hl,hs,ha,h₁]
    · linarith only [hl,hb,h₁,hg]
  have hm := (half_pos hg).trans_le hw
  have ht := (log_lt_log_iff (by positivity) hy).mp (sub_pos.mp
    (hm.trans_le (show logGap (⌊r⌋₊+1) (⌊N⌋₊-1) ≤
      log ((⌊N⌋₊-1:ℕ):ℝ) - log ((⌊r⌋₊+1:ℕ):ℝ) from min_le_left _ _)))
  refine ⟨Nat.cast_lt.mp ht,hl,hu,hw,?_⟩
  have he : logGap (⌊r⌋₊+1) (⌊N⌋₊-1) ≤ min (log N-log r) (log N/2) :=
    min_le_min (sub_le_sub hu hk) (div_le_div_of_nonneg_right hu (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left he hc₂.le,h₂,hn,hl]

theorem scale_price (hA : 0 < A) (hε : 0 < ε) (hc : 0 < c₀)
    (hC : 0 ≤ C₀) (hc₂ : 0 < c₂) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ {r N : ℝ} {n : ℕ} (o : Site) (h : Site → ℝ),
      2 ≤ r → r < N → N ≤ rho₂ t → (log N)^ε ≤ A*gap r N →
      c₂ * gap r N ≤ log (N / (1+(n:ℝ))) →
      PaperRule (betaC-t) o N c₀ C₀ h →
      Comparison (betaC-t) o h (⌊r⌋₊+1) n (⌊N⌋₊-1)
        (C * exp (-(marginRate c₂*(gap r N)^((1:ℝ)/4)))) := by
  have hC' : 0 ≤ 8*C₀ := by positivity
  obtain ⟨J₀,h₀⟩ := transmission (show 0 < 2*A by positivity) hε hc hC' (half_pos hc₂)
  obtain ⟨J₁,h₁⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hε).eventually
    (eventually_ge_atTop (A * max (4*log 4) (2*log 4/c₂))))
  let J := max J₁ (max 0 (J₀+log 4))
  let R := ⌈exp J⌉₊
  let C := max 1 (2*localMass (8*C₀) R * exp (marginRate c₂*J^((1:ℝ)/4)))
  have hC₁ : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC₁,?_⟩
  filter_upwards [h₀,self_mem_nhdsWithin,
      (eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t hcomp ht hβ r N n o h hr hN hρ hg hn ha
  change 0 < t at ht
  have hγ : betaC/2 ≤ betaC-t := by linarith only [hβ]
  have hγ' := (half_pos critical_point_bounds.1).le.trans hγ
  have hp : 0 < N := by linarith
  have hu := gap_pos hr hN
  obtain ⟨hn',hn''⟩ := gap_shift hr hN hc₂ hn
  have hj : 0 ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have he := ha.admissible hγ' (hr.trans hN.le) hC le_rfl
  rcases le_total J (log N) with hw|hw
  · obtain ⟨h₁',h₂'⟩ := max_le_iff.mp
      (le_of_mul_le_mul_left ((h₁ _ ((le_max_left _ _).trans hw)).trans hg) hA)
    have hv : 2 * log 4 ≤ c₂ * gap r N := ((div_le_iff₀ hc₂).mp h₂').trans_eq (mul_comm _ _)
    obtain ⟨hl,hs,hy,hf,hg'⟩ := real_room hr hN hc₂ h₁' hv hn''
    have hx : J₀ + log 4 ≤ log N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hw)
    have hz : (log ((⌊N⌋₊-1:ℕ):ℝ))^ε ≤ 2*A*logGap (⌊r⌋₊+1) (⌊N⌋₊-1) := by
      refine (rpow_le_rpow (log_natCast_nonneg _) hy hε.le).trans (hg.trans ?_)
      linarith only [mul_le_mul_of_nonneg_left hf hA.le]
    have hm := (Nat.sub_le ⌊N⌋₊ 1).trans (Nat.floor_le_ceil N)
    have hc' := hcomp o h (Nat.succ_pos _) hl
      (((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hp.le)).trans hρ)
      (by linarith only [hx,hs]) hz hg' (he.reduce hm)
    apply hc'.restrict le_rfl le_rfl le_rfl
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le hC₁)
    rw [exp_le_exp,neg_le_neg_iff,marginRate,mul_assoc,← mul_rpow
      (by norm_num : 0 ≤ (1:ℝ)/2) hu.le,one_div,inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (half_pos hu).le hf (by norm_num)) (movedRate_pos (half_pos hc₂)).le
  · have hs := summable_of_lt_betaC hγ' (sub_lt_self _ ht)
    have hR : ⌈N⌉₊ ≤ R := Nat.ceil_mono ((log_le_iff_le_exp hp).mp hw)
    have hm : ⌊r⌋₊+1 ≤ ⌈N⌉₊ := (Nat.floor_lt (by linarith : 0 ≤ r)).mpr
      (hN.trans_le (Nat.le_ceil _))
    have hs' := he.small hγ hs hC' hm hn' (Nat.ceil_pos.mpr hp) hR (⌊N⌋₊-1)
    apply hs'.restrict le_rfl le_rfl le_rfl
    have hd : gap r N ≤ J := (min_le_right _ _).trans (by linarith only [hw,hj])
    have hv := mul_le_mul_of_nonneg_left
      (rpow_le_rpow hu.le hd (by norm_num : 0 ≤ (1:ℝ)/4)) (marginRate_pos hc₂).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    rw [mul_assoc,← exp_add]
    exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (localMass_pos _ _).le)
      (one_le_exp_iff.mpr (by linarith only [hv]))

end
end IsingLattice.Grid
