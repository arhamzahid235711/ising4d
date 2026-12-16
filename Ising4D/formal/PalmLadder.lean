import Ising4D.formal.PalmGrid

/-!
# The lower-tail ladder from a single power-gap comparison

Fix a ratio D larger than four. The first required level b may be
large depending on D and the constants in the fine mesh. Above b
we use the same joint variation input as for that mesh. No input
on the law conditioned on a small earlier count occurs.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

variable {b D M v : ℝ}

def LadderStart (A K M ε D b : ℝ) : Prop :=
  Ample A K M ε b ∧ 42200*(1+D)^4*D^2 ≤ b^(1-ε)

theorem LadderStart.eventually (A K M D : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ b in atTop, LadderStart A K M ε D b :=
  (Ample.eventually A K M hε hε').and (eventually_power (sub_pos.mpr hε') _)

theorem LadderStart.mono (h : LadderStart A K M ε D b) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hb : b ≤ v) : LadderStart A K M ε D v :=
  ⟨h.1.mono hε hε' hb,h.2.trans
    (rpow_le_rpow (zero_le_one.trans h.1.1) hb (sub_nonneg.mpr hε'))⟩

theorem LadderStart.error (h : LadderStart A K M ε D b) (hD : 0 < D) :
    42200*b^(-1+ε)*(1+D)^4 ≤ 1/D^2 := by
  have hb := zero_lt_one.trans_le h.1.1
  rw [show -1+ε = -(1-ε) by ring,rpow_neg hb.le,mul_right_comm,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using h.2)

/-- A single triple, with the level v itself serving as the reference
scale for the gap. The outer observation uses its own fine mesh. -/
theorem ladder_step (hβ : 0 ≤ β) (hG : Summable (G β)) (hA : InfraredMajorant β A)
    (h : Growth β K) (hm : PowerMix β ε K M U) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hD : 4 < D) (hv : LadderStart A K M ε D v) (ht : D*v ≤ mass β U) :
    let L := cut β U v
    let r := cut β U (2*v)
    let z := cut β U (D*v)
    let a := mass β z
    L ≤ r ∧ r ≤ z ∧ D*v ≤ a ∧ 4*D*clock β a r ≤ 9 ∧
    |transform β (radialBand r z) (D/a) - annulusCurve (clock β a r) D| ≤ 1/D^2 ∧
    CountTV β L r z (D^2/(D*v)^2) := by
  have hv' := zero_lt_one.trans_le hv.1.1
  have hk := hv.1.2.2.1.trans (rpow_le_self_of_one_le hv.1.1 hε')
  have hp : 0 < D := by linarith
  have hc : K < v := by linarith [h.1]
  have h₁ : v ≤ 2*v := by linarith
  have h₂ : 2*v ≤ D*v := by nlinarith
  have h₃ := h₁.trans h₂
  obtain ⟨hL,_,hl⟩ := crossing hβ hG h hc (h₃.trans ht)
  obtain ⟨_,hr,hr'⟩ := crossing hβ hG h (hc.trans_le h₁) (h₂.trans ht)
  have hz := cut_ge ht
  have hj : v/2 ≤ mass β (cut β U (2*v)) - mass β (cut β U v) := by
    linarith only [hl,hr,hk,hv']
  have hg := h.separated (show 0 < cut β U v by omega)
    (show K < mass β (cut β U (2*v)) - mass β (cut β U v) by linarith only [hj,hk,h.1])
  have hm' := cut_mono β U h₂
  have ha := hv.mono hε.le hε' (h₃.trans hz)
  dsimp only
  refine ⟨cut_mono β U h₁,hm',hz,?_,?_,?_⟩
  · change 4*D*(mass β (cut β U (2*v))/mass β (cut β U (D*v))) ≤ 9
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (hv'.trans_le (h₃.trans hz))).mpr
    have hs : 4*mass β (cut β U (2*v)) ≤ 9*v := by linarith
    linarith only [hz,mul_le_mul_of_nonneg_left hs hp.le]
  · exact (power_annulus hβ hG hA h (hm.restrict (cut_le _ _ _)) hε hε'
      ha.1 hp.le hm').trans (ha.error hp)
  · have hu := hm.step h hv' (rpow_le_self_of_one_le hv.1.1 hε') le_rfl hε hε'
      hL hg.le (by linarith only [hl,hk,h.1]) hj hv.1.2.2.2.1 hm' (cut_le _ _ _)
    refine hu.weaken ?_
    rw [show D^2/(D*v)^2 = 1/v^2 by rw [mul_pow]; field_simp]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hv.1.1 (by norm_num))

theorem level_mono (hb : 0 < b) (hD : 1 ≤ D) : Monotone (level b D) :=
  fun _ _ hi => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hi) hb.le

theorem ladder (hβ : 0 ≤ β) (hG : Summable (G β)) (hA : InfraredMajorant β A)
    (h : Growth β K) (hm : PowerMix β ε K M U) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hD : 4 < D) (hb : LadderStart A K M ε D b) (ht : level b D n ≤ mass β U) :
    TailMesh β b (D^2) D (fun i => cut β U (level b D i))
      (fun i => cut β U (2*level b D i)) n := by
  have hl := level_mono (zero_lt_one.trans_le hb.1.1) (show 1 ≤ D by linarith)
  intro i hi
  have hv := hl (show 0 ≤ i from Nat.zero_le i)
  simp only [level,pow_zero,mul_one] at hv
  have hp := (hl (show i+1 ≤ n from hi)).trans ht
  dsimp only
  rw [level_succ] at hp ⊢
  exact ladder_step hβ hG hA h hm hε hε' hD (hb.mono hε.le hε' hv) hp

theorem top_level (hb : 0 < b) (hD : 1 < D) (ht : b ≤ a) :
    ∃ n : ℕ, level b D n ≤ a ∧ a ≤ D*level b D n := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hb).mpr ht) hD
  refine ⟨n,?_,?_⟩
  · rw [level,mul_comm]
    exact (le_div_iff₀ hb).mp hn
  · rw [← level_succ,level,mul_comm]
    exact ((div_lt_iff₀ hb).mp hn').le

end
end IsingLattice.PalmEstimate
