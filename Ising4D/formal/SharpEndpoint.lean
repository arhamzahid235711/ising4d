import Ising4D.formal.SharpMoment
import Ising4D.formal.SharpLength

/-!
# Endpoint moments before the spatial amplitude is known

A single finite volume satisfying the sharp-length criterion bounds
all even moments of the independent terminal displacement. The
thirty-second moment needs only a polynomial loss in T. This is used
for a high cap at the first cut, before the sixteenth-moment bootstrap.
-/

namespace IsingLattice.Endpoint
noncomputable section
open Filter Finset Thermal
open scoped Topology

variable {β I C b : ℝ} {k p n₀ : ℕ} {S : Finset Site}

theorem three_powers (hp : Even p) (x y z : ℝ) (hz : |z| ≤ 1) :
    (x-y-z)^p ≤ 3^p * (x^p + y^p + 1) := by
  let M := max (max |x| |y|) (1:ℝ)
  have hx : |x| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hy : |y| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h1 : 1 ≤ M := le_max_right _ _
  have h : |x-y-z| ≤ 3 * M := by
    linarith only [abs_sub (x-y) z, abs_sub x y, hx,hy,h1,hz]
  have hm : M^p ≤ x^p + y^p + 1 := by
    have hx0 := hp.pow_nonneg x
    have hy0 := hp.pow_nonneg y
    rcases le_total (max |x| |y|) (1:ℝ) with h'|h'
    · rw [show M = 1 from max_eq_right h', one_pow]
      exact le_add_of_nonneg_left (add_nonneg hx0 hy0)
    · rw [show M = max |x| |y| from max_eq_left h']
      rcases le_total |x| |y| with he|he
      · rw [max_eq_right he, ← abs_pow, abs_of_nonneg hy0]
        linarith only [hx0]
      · rw [max_eq_left he, ← abs_pow, abs_of_nonneg hx0]
        linarith only [hy0]
  have hle := pow_le_pow_left₀ (abs_nonneg _) h p
  rw [← abs_pow,abs_of_nonneg (hp.pow_nonneg _),mul_pow] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hm (by positivity))

theorem even_mass (i : Fin 4) (hp : Even p) (hβ : 0 ≤ β) (hs : Summable (G β))
    (e : Site) (he : |(e i : ℝ)| ≤ 1) :
    testMass (majorant (G β)) (coordinatePower i p) e ≤
      3^p * (2 * axialMoment i p β * chi β + (chi β)^2) := by
  let H := fun x => coordinatePower i p x * G β x
  have hn (x : Site) : 0 ≤ H x := mul_nonneg (hp.pow_nonneg _) (G_nonneg hβ _)
  have hM : Summable H := axialMoment_summable hβ hs i p
  have hg := G_nonneg hβ
  have hu := ((prod_mass hM hs hn hg).add (prod_mass hs hM hg hn)).add (prod_mass hs hs hg hg)
  let r := Equiv.prodCongr (Equiv.refl Site) (Equiv.addRight e)
  have hsum := r.summable_iff.mpr
    (endpoint_polynomial_summable hβ hs zero_le_one (coordinatePower_bound i p) e)
  rw [testMass, ← r.tsum_eq]
  refine le_trans (hasSum_le ?_ hsum.hasSum (hu.mul_left ((3:ℝ)^p))) ?_
  · rintro ⟨x,y⟩
    have h := mul_le_mul_of_nonneg_right (three_powers hp (x i) (y i) (e i) he)
      (mul_nonneg (hg x) (hg y))
    change coordinatePower i p (x-(y+e)) * (G β (x-0) * G β (y+e-e)) ≤
      3^p * (H x * G β y + G β x * H y + G β x * G β y)
    simp only [sub_zero, add_sub_cancel_right, H, coordinatePower, Pi.sub_apply, Pi.add_apply,
      Int.cast_sub, Int.cast_add, ← sub_sub]
    exact h.trans_eq (by ring)
  · change 3^p * (axialMoment i p β * chi β + chi β * axialMoment i p β + chi β * chi β) ≤ _
    exact le_of_eq (by ring)

theorem unrestricted_even (i : Fin 4) (hp : Even p) (hβ : 0 ≤ β) (hs : Summable (G β)) :
    unrestrictedEndpoint β (coordinatePower i p) ≤
      3^p * (2 * (axialMoment i p β / chi β) + 1) := by
  have hc := chi_pos hβ hs
  have h (j : Fin 4) : |(step j i : ℝ)| ≤ 1 := by unfold step; split <;> simp
  have h' (j : Fin 4) : |((-step j) i : ℝ)| ≤ 1 := by simpa using h j
  let M := 3^p * (2 * axialMoment i p β * chi β + (chi β)^2)
  have hsum : directions (testMass (majorant (G β)) (coordinatePower i p)) ≤ 8*M := by
    rw [← directions_const]
    exact sum_le_sum fun j _ => add_le_add
      (even_mass i hp hβ hs _ (h j)) (even_mass i hp hβ hs _ (h' j))
  rw [unrestrictedEndpoint,div_le_iff₀ (endpoint_den_pos hβ hs)]
  refine hsum.trans_eq ?_
  unfold M
  field_simp
  ring

def highBudget : ℝ := 3^32 * (2*(4+2*(101:ℝ)^32)+1)

theorem highBudget_pos : 0 < highBudget := by unfold highBudget; positivity

theorem endpoint32 (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β)) (h : SharpSet β k S) :
    unrestrictedEndpoint β (coordinatePower i 32) ≤ highBudget * (2*(k:ℝ)+1)^32 := by
  refine (unrestricted_even i (by decide : Even 32) hβ hs).trans ?_
  have hM := (div_le_iff₀ (chi_pos hβ hs)).mpr (h.moment32 hβ i)
  have hr : 1 ≤ (2*(k:ℝ)+1)^32 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  rw [highBudget,mul_assoc,add_mul,one_mul,mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hM (by norm_num))
    hr) (by positivity)

theorem radius_height (i : Fin 4) (hir : InfraredMajorant betaC I) {t : ℝ}
    (ht : 0 < t) (hc : t < betaC) (hχ : 162*I ≤ chi (betaC-t))
    (hr : (2*(k:ℝ)+1)*Real.sqrt t ≤ C*T t) :
    (2*(k:ℝ)+1)^2 ≤ 8*C^2*(1296*I) * T t^2 * height i (betaC-t) := by
  have hb := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hb.le (sub_lt_self _ ht)
  have hI := hir.lower hb.le (sub_le_self _ ht.le)
  have hi := zero_le_one.trans (hI.one_le hb.le)
  have hm := (m2_scale_lower i hb.le hs hI hχ).trans
    (mul_le_mul_of_nonneg_left (show m2 i (betaC-t) ≤ height i (betaC-t)
      from le_add_of_nonneg_right (by norm_num)) (by positivity))
  have hn := (div_le_iff₀ (by positivity : (0:ℝ) < 8*t)).mp (chi_lower ht hc)
  have hR := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow,Real.sq_sqrt ht.le,mul_pow] at hR
  have hv := mul_le_mul_of_nonneg_left hn (sq_nonneg (2*(k:ℝ)+1))
  refine le_trans (b := 8*C^2 * T t^2 * chi (betaC-t)) ?_ ?_
  · linarith only [hv,mul_le_mul_of_nonneg_right hR (chi_pos hb.le hs).le]
  · exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8*C^2*T t^2)).trans_eq (by ring)

def Rough32 (i : Fin 4) (A : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, unrestrictedEndpoint (betaC-t) (coordinatePower i 32) ≤
    A * T t^32 * height i (betaC-t)^16

theorem rough32 (i : Fin 4) (hm : NearAxial) (hb : 0 < b) (hdp : SharpAxial n₀ b)
    (hir : InfraredMajorant betaC I) : ∃ A : ℝ, 0 ≤ A ∧ Rough32 i A := by
  obtain ⟨C,_,h⟩ := envelope_witness hm hb hdp hir
  have hp := highBudget_pos
  have hχ := critical_limits.1.comp (gap_tendsto_left betaC)
  refine ⟨highBudget * (8*C^2*(1296*I))^16,by positivity,?_⟩
  filter_upwards [eventual_logSize_lower ordered_nonempty,h,hχ.eventually_ge_atTop (162*I)]
    with t ht hx hg
  obtain ⟨k,⟨S,hS⟩,hr⟩ := hx
  have hβ := (sub_pos.mpr ht.2.1).le
  have hs := summable_of_lt_betaC hβ (sub_lt_self _ ht.1)
  have hu := radius_height i hir ht.1 ht.2.1 hg hr
  have hv := pow_le_pow_left₀ (by positivity) hu 16
  rw [← pow_mul] at hv
  refine (endpoint32 i hβ hs hS).trans ((mul_le_mul_of_nonneg_left hv hp.le).trans_eq ?_)
  ring

end
end IsingLattice.Endpoint
