import Ising4D.formal.SharpExit
import Ising4D.formal.MomentRadius

/-!
# Quantitative moments from one sharp-length witness

Each exit has weight tanh β times a free correlation in the witness
domain. A spatial translation by at most one diameter plus one step
increases the p-th power by a factor at most 3/2 and a fixed multiple
of the p-th power of that radius. The resulting coefficient of the
moment on the right is at most 3/4.
-/

namespace IsingLattice
noncomputable section
open Finset Real IsingCurrent Simon Endpoint
open scoped Classical

variable {β K R : ℝ} {k p : ℕ} {S : Finset Site}

theorem small_translation (hK : 0 < K) (hp : Even p) (hd : (1+1/K)^p ≤ 3/2)
    {x z : ℝ} (hz : |z| ≤ R) :
    x^p ≤ (3/2)*(x-z)^p + (K+1)^p * R^p := by
  have hR := (abs_nonneg z).trans hz
  have h : |x| ≤ |x-z| + R := (le_trans
    (by rw [sub_add_cancel] : |x| ≤ |x-z+z|) (abs_add_le _ _)).trans (add_le_add le_rfl hz)
  conv_lhs => rw [← abs_of_nonneg (hp.pow_nonneg x),abs_pow]
  by_cases h₁ : |x-z| ≤ K*R
  · have h₂ : |x| ≤ (K+1)*R := by linarith only [h,h₁]
    have h₃ := pow_le_pow_left₀ (abs_nonneg x) h₂ p
    rw [mul_pow] at h₃
    exact h₃.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (hp.pow_nonneg _)))
  · have h₂ : R ≤ 1/K*|x-z| := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hK,mul_comm]
      exact (not_le.mp h₁).le
    have h₃ := pow_le_pow_left₀ (abs_nonneg x) (show |x| ≤ (1+1/K)*|x-z| by
      linarith only [h,h₂]) p
    rw [mul_pow,←abs_pow (x-z),abs_of_nonneg (hp.pow_nonneg (x-z))] at h₃
    exact h₃.trans ((mul_le_mul_of_nonneg_right hd (hp.pow_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity)))

namespace SharpMoment

def allowance (K R : ℝ) (p : ℕ) := (K+1)^p * R^p

def moved (i : Fin 4) (p : ℕ) (β K R : ℝ) (v x : Site) :=
  (3/2)* (coordinatePower i p (x-v) * G β (x-v)) + allowance K R p * G β (x-v)

def movedSum (i : Fin 4) (p : ℕ) (β K R : ℝ) :=
  (3/2)*axialMoment i p β + allowance K R p * chi β

theorem moved_sum (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β)) (p : ℕ)
    (K R : ℝ) (v : Site) :
    HasSum (moved i p β K R v) (movedSum i p β K R) := by
  have h := (Equiv.subRight v).hasSum_iff.mpr (axialMoment_summable hβ hs i p).hasSum
  have ha : HasSum (fun x => G β (x-v)) (chi β) :=
    (G_row_tsum β v) ▸ (G_row_summable hs v).hasSum
  exact (h.mul_left _).add (ha.mul_left _)

theorem moved_le (i : Fin 4) (hβ : 0 ≤ β) (hK : 0 < K) (hp : Even p)
    (hd : (1+1/K)^p ≤ 3/2) {v : Site} (hv : (maxRadius v:ℝ) ≤ R) (x : Site) :
    coordinatePower i p x * G β (x-v) ≤ moved i p β K R v x := by
  have h := small_translation hK hp hd (x := (x i:ℝ)) ((coord_abs_le v i).trans hv)
  have h' : coordinatePower i p x ≤ (3/2)*coordinatePower i p (x-v) + allowance K R p := by
    simpa only [coordinatePower,Pi.sub_apply,Int.cast_sub,allowance] using h
  simpa only [add_mul,mul_assoc,moved] using mul_le_mul_of_nonneg_right h' (G_nonneg hβ (x-v))

def edge (S : Finset Site) (i : Fin 4) (p : ℕ) (β K R : ℝ) (e : Site × Site) (x : Site) :=
  exitWeight S β e.1 e.2 * moved i p β K R e.2 x +
  exitWeight S β e.2 e.1 * moved i p β K R e.1 x

theorem edge_sum (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β)) (p : ℕ)
    (K R : ℝ) (S : Finset Site) :
    HasSum (fun x => ∑ e ∈ plusBonds S, edge S i p β K R e x)
      (exitTotal S β * movedSum i p β K R) := by
  rw [exitTotal,sum_mul]
  apply hasSum_sum (f := edge S i p β K R)
  intro e _
  rw [add_mul]
  exact ((moved_sum i hβ hs p K R e.2).mul_left _).add
    ((moved_sum i hβ hs p K R e.1).mul_left _)

theorem cut_le (i : Fin 4) (hs : SharpSet β k S) (hβ : 0 ≤ β) (hK : 0 < K)
    (hp : Even p) (hd : (1+1/K)^p ≤ 3/2) (x : Site) :
    coordinatePower i p x * cutKernel S β x ≤
      ∑ e ∈ plusBonds S, edge S i p β K (2*k+1) e x := by
  rw [cutKernel,mul_sum]
  apply sum_le_sum
  intro e he
  obtain ⟨h₁,h₂⟩ := hs.neighbours he
  rw [cutTerm,mul_add,mul_left_comm (coordinatePower i p x),
    mul_left_comm (coordinatePower i p x)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (moved_le i hβ hK hp hd (by exact_mod_cast h₂) x)
      (exitWeight_nonneg hβ _ _ _))
    (mul_le_mul_of_nonneg_left (moved_le i hβ hK hp hd (by exact_mod_cast h₁) x)
      (exitWeight_nonneg hβ _ _ _))

theorem profile_le (i : Fin 4) (hs : SharpSet β k S) (hβ : 0 ≤ β) (hK : 0 < K)
    (hp : Even p) (hd : (1+1/K)^p ≤ 3/2) (x : Site) :
    coordinatePower i p x * G β x ≤
      (2*(k:ℝ)+1)^p * G β x + tanh β *
        ∑ e ∈ plusBonds S, edge S i p β K (2*k+1) e x := by
  have hn := bond_tanh_nonneg _ hβ
  have hc : 0 ≤ coordinatePower i p x := hp.pow_nonneg _
  have hh := cut_le i hs hβ hK hp hd x
  by_cases hx : x ∈ S
  · have hv : (maxRadius x:ℝ) ≤ 2*k := by exact_mod_cast maxRadius_le.mpr (hs.contained hx)
    have h : coordinatePower i p x ≤ (2*(k:ℝ)+1)^p := by
      have hb := pow_le_pow_left₀ (abs_nonneg _) ((coord_abs_le x i).trans
        (hv.trans (le_add_of_nonneg_right zero_le_one))) p
      rwa [←abs_pow,abs_of_nonneg (hp.pow_nonneg _)] at hb
    have hu : 0 ≤ cutKernel S β x := sum_nonneg fun _ _ => cutTerm_nonneg hβ S x _
    exact (mul_le_mul_of_nonneg_right h (G_nonneg hβ x)).trans
      (le_add_of_nonneg_right (mul_nonneg hn ((mul_nonneg hc hu).trans hh)))
  · have h := cut_simon_lieb hβ S hs.2.1 x
    rw [if_neg hx,zero_add] at h
    apply (mul_le_mul_of_nonneg_left h hc).trans
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hh hn).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (G_nonneg hβ _)))

end SharpMoment
open SharpMoment

theorem SharpSet.moment (hs : SharpSet β k S) (hβ : 0 ≤ β) (i : Fin 4) (hp : Even p)
    (hK : 0 < K) (hd : (1+1/K)^p ≤ 3/2) :
    axialMoment i p β ≤ (4+2*(K+1)^p) * (2*(k:ℝ)+1)^p * chi β := by
  have hg := summable_of_exit hβ S hs.2.1 ((hs.contract hβ).trans_lt (by norm_num))
  have hu := edge_sum i hβ hg p K (2*k+1) S
  have hh : axialMoment i p β ≤ (2*(k:ℝ)+1)^p * chi β +
      tanh β * (exitTotal S β * movedSum i p β K (2*k+1)) :=
    hasSum_le (profile_le i hs hβ hK hp hd) (axialMoment_summable hβ hg i p).hasSum
      ((hg.hasSum.mul_left _).add (hu.mul_left _))
  have hc := chi_pos hβ hg
  have hm : 0 ≤ axialMoment i p β :=
    tsum_nonneg fun x => mul_nonneg (hp.pow_nonneg _) (G_nonneg hβ _)
  have hv : 0 ≤ movedSum i p β K (2*k+1) := by unfold movedSum allowance; positivity
  rw [←mul_assoc (tanh β)] at hh
  have h := hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hs.contract hβ) hv))
  unfold movedSum allowance at h
  linarith only [h]

theorem SharpSet.moment32 (hs : SharpSet β k S) (hβ : 0 ≤ β) (i : Fin 4) :
    axialMoment i 32 β ≤ (4+2*(101:ℝ)^32) * (2*(k:ℝ)+1)^32 * chi β := by
  simpa only [show (100:ℝ)+1=101 by norm_num] using hs.moment hβ i
    (by decide : Even 32) (by norm_num : (0:ℝ)<100) (by norm_num)

end
end IsingLattice
