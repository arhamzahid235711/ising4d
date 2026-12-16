import Ising4D.formal.DPInput
import Ising4D.formal.NeutralRate

/-!
# Uniform spin estimates used in the crossing argument

The only geometric inputs to the last theorem are the pointwise critical
infrared bound, the two MMS comparisons and the axial DP inequality.
We separate unconditional sharp-set implications from those inputs.
-/

namespace IsingLattice
noncomputable section
open Finset Filter Real Simon IsingCurrent Thermal
open scoped Topology

variable {β A b : ℝ} {S : Finset Site} {k n₀ : ℕ}

theorem critical_no_exit (k : ℕ) : ¬ AtSharpScale betaC k := by
  rintro ⟨S,h⟩
  exact nonsummable_betaC ordered_nonempty (summable_of_exit critical_point_bounds.1.le S
    h.2.1 ((h.contract critical_point_bounds.1.le).trans_lt (by norm_num)))

theorem SharpSet.row_le (h : SharpSet β k S) (hβ : 0 ≤ β) :
    chi β ≤ 2 * spinSum β (2*k) := by
  have hs := summable_of_exit hβ S h.2.1 ((h.contract hβ).trans_lt (by norm_num))
  have hp : 0 ≤ chi β := (chi_pos hβ hs).le
  let f := fun x => if x ∈ box (2*k) then G β x else 0
  have hf : HasSum f (spinSum β (2*k)) := by
    have h₀ (x) (hx : x ∉ box (2*k)) : f x = 0 := if_neg hx
    have he : ∑' x, f x = spinSum β (2*k) := by
      rw [tsum_eq_sum h₀,spinSum]
      exact sum_congr rfl fun _ hx => if_pos hx
    rw [← he]
    exact (summable_of_ne_finset_zero h₀).hasSum
  have ht (e : Site × Site) (_ : e ∈ plusBonds S) :
      HasSum (fun x => cutTerm S β x e)
        ((exitWeight S β e.1 e.2 + exitWeight S β e.2 e.1) * chi β) := by
    rw [add_mul]
    have hr (v : Site) : HasSum (fun x => G β (x-v)) (chi β) :=
      (G_row_tsum β v) ▸ (G_row_summable hs v).hasSum
    exact ((hr _).mul_left _).add ((hr _).mul_left _)
  have hu : HasSum (cutKernel S β) (exitTotal S β * chi β) := by
    rw [exitTotal, sum_mul]
    exact hasSum_sum (f := fun e x => cutTerm S β x e) ht
  have hterm (x : Site) : G β x ≤ f x + tanh β * cutKernel S β x := by
    by_cases hx : x ∈ box (2*k)
    · have hn : 0 ≤ cutKernel S β x := sum_nonneg fun _ _ => cutTerm_nonneg hβ _ _ _
      rw [show f x = G β x from if_pos hx]
      exact le_add_of_nonneg_right (mul_nonneg (bond_tanh_nonneg _ hβ) hn)
    · have hx' : x ∉ S := fun hS => hx (h.contained hS)
      simpa only [f,if_neg hx,if_neg hx'] using cut_simon_lieb hβ S h.2.1 x
  have hm : chi β ≤ spinSum β (2*k) + tanh β * (exitTotal S β * chi β) :=
    hasSum_le hterm hs.hasSum (hf.add (hu.mul_left (tanh β)))
  linarith only [hm,mul_le_mul_of_nonneg_right (h.contract hβ) hp]

theorem SharpSet.chi_le (h : SharpSet β k S) (hβ : 0 ≤ β)
    (hIR : InfraredMajorant β A) : chi β ≤ 482 * A * (k : ℝ)^2 := by
  have hA := zero_le_one.trans (hIR.one_le hβ)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h.1
  refine (h.row_le hβ).trans ((mul_le_mul_of_nonneg_left
    (infrared_box hβ hIR (2*k)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  push_cast
  have h₁ : 2 * (1+40*(2*(k:ℝ))*(2*k+1)) ≤ 482 * (k:ℝ)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h₁ hA]

theorem short_radius_no_exit (hIR : InfraredMajorant betaC A)
    {t : ℝ} (ht : 0 < t) (hc : t < betaC)
    (hk : 3856 * A * (k : ℝ)^2 * t < 1) : ¬ AtSharpScale (betaC-t) k := by
  rintro ⟨S,hS⟩
  have hβ := sub_nonneg.mpr hc.le
  have hu := (chi_lower ht hc).trans (hS.chi_le hβ (hIR.lower hβ (sub_le_self _ ht.le)))
  linarith only [(div_le_iff₀ (by positivity : (0:ℝ) < 8*t)).mp hu,hk]

theorem spin_loglog (hm : NearAxial) (hb : 0 < b) (hdp : SharpAxial n₀ b)
    (hβ : β ∈ Set.Icc (betaC/2) betaC)
    (hr : 3 ≤ k) (hcut : ¬ AtSharpScale β (4*k)) :
    log (log k) ≤ logBubbleConstant (hardyConstant b (initialAxis n₀)) * bubble (G β) k :=
  loglog_bubble (hm β hβ) (G_zero ((half_pos critical_point_bounds.1).le.trans hβ.1))
    hb (initialAxis_pos _) (initialAxis_le hβ.1 (hm β hβ)) (hdp β hβ _ hcut) hr le_rfl

theorem DP13.envelope (h₀ : 1 ≤ n₀) (hb : 0 < b) (hd : DP13 n₀ b)
    (hu : NearUpper) (hm : NearAxial) (hIR : InfraredMajorant betaC A) :
    ∃ C : ℝ, SharpEnvelope betaC C 2 (log 2) :=
  sharp_envelope hm (div_pos hb (mul_pos (by norm_num) critical_point_bounds.1))
    (hd.axial h₀ hu) hIR

/-- The count in (neutralmass) on arbitrary, possibly different finite
subgraphs, with both vacuum denominators, before conditioning on sources. -/
theorem DP13.neutral (h₀ : 1 ≤ n₀) (hb : 0 < b) (hd : DP13 n₀ b)
    (hu : NearUpper) (hm : NearAxial) (hIR : InfraredMajorant betaC A) :
    ∃ m₀ : ℕ, ∀ m M : ℕ, m₀ ≤ m → 32*m ≤ M →
      ∀ (S : Finset Site) (j k : bonds S → ℝ),
        (∀ e, 0 ≤ j e) → (∀ e, j e ≤ betaC) → (∀ e, 0 ≤ k e) → (∀ e, k e ≤ betaC) →
        (∀ e, ¬ Detector.belt (spinGraph S) (spinRadius S) m M e → j e = k e) →
      ∀ a x b y : S,
      pairW (spinGraph S) j k (pair a x) (pair b y)
        (neutralCount (spinGraph S) (Detector.belt (spinGraph S) (spinRadius S) m M)
          (MeetsBoth (heightLevel (spinRadius S) (2*m)) (heightLevel (spinRadius S) (M/2)))
          a x b y) ≤
        correlation (spinGraph S) j (pair a x) * correlation (spinGraph S) k (pair b y) *
          (neutralFactor 2 A * ((m : ℝ)^2 * crossingLog m * crossingLog M / (M : ℝ)^2)) := by
  obtain ⟨C,hC⟩ := hd.envelope h₀ hb hu hm hIR
  exact uniform_neutral_crossings hC hIR (zero_le_one.trans (hIR.one_le critical_point_bounds.1.le))

end
end IsingLattice
