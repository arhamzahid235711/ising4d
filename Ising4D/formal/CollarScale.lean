import Ising4D.formal.LatticeCollar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The scale in the softened-collar estimate

We reduce uniform inverse powers on a macroscopic shell to the published
sharp decay estimate and the upper length bound. The hypotheses are
stated directly on the homogeneous free spin two-point function. The
length parameter need not be identified with a particular definition as
long as both estimates hold with the same positive value.
-/

namespace IsingLattice

noncomputable section

open Real Filter
open scoped Topology

/-- L(m) from the crossing estimates. -/
def crossingLog (m : ℕ) : ℝ := log ((m : ℝ) + 2)^8

def crossingScale (m : ℕ) : ℝ := crossingLog m / (m : ℝ)^2

/-- A change of the homogeneous coupling, measured downwards from β. -/
def softenedTime (β : ℝ) (m : ℕ) : ℝ := β - exp (-crossingScale m) * β

/-- The explicit analytic input used by the softening argument.
The first inequality is the upper bound from (bcompare). Dropping the
prefactor bounded by one in (sharpdecay) gives the second. -/
structure SharpEnvelope (β A B c : ℝ) : Prop where
  positive : 0 < β
  length_nonneg : 0 ≤ A
  constant_nonneg : 0 ≤ B
  rate_pos : 0 < c
  bounds : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ * √t ≤ A * log (1/t) ∧
      ∀ v : Site, v ≠ 0 → G (β-t) v ≤ B * exp (-(c * (maxRadius v : ℝ) / ℓ))

/-- A uniform exterior bound beyond m/q. For the neutral crossing
estimate q = 32 suffices even with integer rounding. -/
def SoftTail (β : ℝ) (q m p : ℕ) (B : ℝ) : Prop :=
  ∀ v : Site, m ≤ q * maxRadius v →
    G (exp (-crossingScale m) * β) v * (m : ℝ)^p ≤ B

theorem crossingLog_one {m : ℕ} (hm : 0 < m) (hl : 1 ≤ log (m : ℝ)) :
    1 ≤ crossingLog m := by
  exact one_le_pow₀ (hl.trans (log_le_log (Nat.cast_pos.mpr hm) (by linarith)))

theorem crossingScale_pos {m : ℕ} (hm : 0 < m) : 0 < crossingScale m := by
  have hl : 0 < log ((m : ℝ) + 2) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  unfold crossingScale crossingLog
  positivity

theorem crossingScale_tendsto : Tendsto crossingScale atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun m => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((tendsto_pow_log_div_mul_add_atTop 1 (-2) 4 one_ne_zero).comp ht).pow 2
  simpa only [Function.comp_def, one_mul, add_neg_cancel_right, div_pow,
    ← pow_mul, zero_pow (show (2:ℕ) ≠ 0 by decide), crossingScale, crossingLog] using h

theorem softenedTime_tendsto (β : ℝ) : Tendsto (softenedTime β) atTop (𝓝 0) := by
  have h := tendsto_const_nhds (x := β) |>.sub
    ((continuous_exp.continuousAt.tendsto.comp crossingScale_tendsto.neg).mul_const β)
  simpa [Function.comp_def, softenedTime] using h

theorem softenedTime_pos {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m) :
    0 < softenedTime β m := by
  apply sub_pos.mpr
  apply mul_lt_of_lt_one_left hβ
  exact exp_lt_one_iff.mpr (neg_lt_zero.mpr (crossingScale_pos hm))

/-- The temperature decrement is at least half the linear decrement. -/
theorem soften_loss {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    s / 2 ≤ 1 - exp (-s) := by
  have h0 : 0 ≤ 1 - s / 2 := by linarith
  have h1 : 1 ≤ (1 - s / 2) * (s+1) := by nlinarith
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (add_one_le_exp s) h0)
  have h3 := (div_le_iff₀ (exp_pos s)).mpr h2
  rw [one_div, ← exp_neg] at h3
  linarith only [h3]

theorem softenedTime_lower {m : ℕ} {β k : ℝ} (hm : 0 < m)
    (hβ : 0 ≤ β) (hk : 2*k^2 ≤ β) (hs : crossingScale m ≤ 1) :
    k^2 * crossingLog m ≤ softenedTime β m * (m : ℝ)^2 := by
  have hp := crossingScale_pos hm
  have h := soften_loss hp.le hs
  have h' : k^2 * crossingScale m ≤ softenedTime β m := by
    calc
      _ ≤ β * (crossingScale m / 2) := by
        nlinarith only [mul_le_mul_of_nonneg_right hk hp.le]
      _ ≤ β * (1 - exp (-crossingScale m)) := mul_le_mul_of_nonneg_left h hβ
      _ = _ := by unfold softenedTime; ring
  unfold crossingScale at h'
  rw [← mul_div_assoc] at h'
  exact (div_le_iff₀ (by positivity : 0 < (m : ℝ)^2)).mp h'


/-- At the coupling exp(-s) β the upper bound on the length is of
order m / (log m)^3. Here k is any fixed positive number with 2k² ≤ β. -/
theorem softened_length {m : ℕ} {β A k ℓ : ℝ}
    (hm : 0 < m) (hlog : 1 ≤ log (m : ℝ))
    (hβ : 0 < β) (hk : 0 < k) (hkβ : 2*k^2 ≤ β) (hkm : 1 ≤ k^2 * (m : ℝ))
    (hs : crossingScale m ≤ 1) (hA : 0 ≤ A) (hℓ : 0 < ℓ)
    (hlen : ℓ * √(softenedTime β m) ≤ A * log (1 / softenedTime β m)) :
    ℓ * k * (log (m : ℝ))^3 ≤ 3 * A * (m : ℝ) := by
  let t := softenedTime β m
  have ht : 0 < t := softenedTime_pos hβ hm
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog' : 0 < log (m : ℝ) := zero_lt_one.trans_le hlog
  have hbase : k^2 * crossingLog m ≤ t * (m : ℝ)^2 := softenedTime_lower hm hβ.le hkβ hs
  have hdiv : 1 / t ≤ (m : ℝ)^3 := by
    apply (div_le_iff₀ ht).mpr
    calc
      _ ≤ k^2 * (m : ℝ) := hkm
      _ ≤ t * (m : ℝ)^2 * (m : ℝ) := mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_right (sq_nonneg k) (crossingLog_one hm hlog)).trans hbase) hm'.le
      _ = _ := by ring
  have hl := log_le_log (one_div_pos.mpr ht) hdiv
  rw [log_pow, show ((3:ℕ) : ℝ) = 3 by norm_num] at hl
  have hsqrt : k * (log (m : ℝ))^4 ≤ √t * (m : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_sqrt ht.le, ← pow_mul]
    apply le_trans _ hbase
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlog'.le (log_le_log hm' (by linarith)) 8) (sq_nonneg k)
  apply le_of_mul_le_mul_right _ hlog'
  calc
    _ = ℓ * (k * log (m : ℝ)^4) := by ring
    _ ≤ ℓ * (√t * (m : ℝ)) := mul_le_mul_of_nonneg_left hsqrt hℓ.le
    _ = ℓ * √t * (m : ℝ) := by ring
    _ ≤ A * (3 * log (m : ℝ)) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (hlen.trans (mul_le_mul_of_nonneg_left hl hA)) hm'.le
    _ = _ := by ring

theorem length_to_power {q m p : ℕ} {A k ℓ c : ℝ}
    (hm : 0 < (m : ℝ)) (hlog : 0 < log (m : ℝ)) (hk : 0 < k)
    (hscale : ℓ * k * log (m : ℝ)^3 ≤ 3 * A * (m : ℝ))
    (hbig : 3 * (q : ℝ) * (p : ℝ) * A ≤ c * k * log (m : ℝ)^2) :
    (q : ℝ) * (p : ℝ) * ℓ * log (m : ℝ) ≤ c * (m : ℝ) := by
  apply le_of_mul_le_mul_right _ (show 0 < k * log (m : ℝ)^2 by positivity)
  calc
    _ = (q : ℝ) * (p : ℝ) * (ℓ * k * log (m : ℝ)^3) := by ring
    _ ≤ (q : ℝ) * (p : ℝ) * (3 * A * (m : ℝ)) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = 3 * (q : ℝ) * (p : ℝ) * A * (m : ℝ) := by ring
    _ ≤ c * k * log (m : ℝ)^2 * (m : ℝ) := mul_le_mul_of_nonneg_right hbig hm.le
    _ = _ := by ring

theorem softTail_of_decay {β B c ℓ : ℝ} {q m p : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hB : 0 ≤ B) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hcost : (q : ℝ) * (p : ℝ) * ℓ * log (m : ℝ) ≤ c * (m : ℝ))
    (hdec : ∀ v : Site, v ≠ 0 → G (β-softenedTime β m) v ≤
      B * exp (-(c * (maxRadius v : ℝ) / ℓ))) :
    SoftTail β q m p B := by
  intro v hv
  have hv' : v ≠ 0 := by
    intro hz
    rw [hz, maxRadius_zero, mul_zero] at hv
    omega
  have h := hdec v hv'
  rw [softenedTime, sub_sub_cancel] at h
  have hR : (m : ℝ) ≤ (q : ℝ) * (maxRadius v : ℝ) := by exact_mod_cast hv
  have hpow : (p : ℝ) * log (m : ℝ) ≤ c * (maxRadius v : ℝ) / ℓ := by
    apply (le_div_iff₀ hℓ).mpr
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq : 0 < (q : ℝ))
    calc
      _ = (q : ℝ) * (p : ℝ) * ℓ * log (m : ℝ) := by ring
      _ ≤ c * (m : ℝ) := hcost
      _ ≤ c * ((q : ℝ) * (maxRadius v : ℝ)) := mul_le_mul_of_nonneg_left hR hc.le
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg m) p)).trans
  rw [mul_assoc]
  apply mul_le_of_le_one_right hB
  have he : (m : ℝ)^p = exp ((p : ℝ) * log (m : ℝ)) := by
    rw [exp_nat_mul, exp_log (Nat.cast_pos.mpr hm)]
  rw [he, ← exp_add, exp_le_one_iff]
  linarith only [hpow]


/-- Every fixed inverse power is available on the exterior with the same
constant B. The lower cutoff for m can depend on the power and on q. -/
theorem eventually_softTail {β A B c : ℝ} (h : SharpEnvelope β A B c)
    {q : ℕ} (hq : 0 < q) (p : ℕ) :
    ∀ᶠ m in atTop, SoftTail β q m p B := by
  obtain ⟨δ,hδ,hb⟩ := h.bounds
  let k := √(β/2)
  have hβ := h.positive
  have hk : 0 < k := sqrt_pos.mpr (by positivity)
  have hkβ : 2*k^2 ≤ β := by
    rw [show k^2 = β/2 from sq_sqrt (by positivity)]
    linarith
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop := tendsto_log_atTop.comp hcast
  have hkm : Tendsto (fun m : ℕ => k^2 * (m : ℝ)) atTop atTop :=
    hcast.const_mul_atTop (by positivity)
  have hbig : Tendsto (fun m : ℕ => c * k * log (m : ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).comp hlog).const_mul_atTop
      (mul_pos h.rate_pos hk)
  filter_upwards [eventually_gt_atTop (0:ℕ), hlog.eventually (eventually_ge_atTop 1),
    hkm.eventually (eventually_ge_atTop 1),
    hbig.eventually (eventually_ge_atTop (3 * (q : ℝ) * (p : ℝ) * A)),
    crossingScale_tendsto.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    (softenedTime_tendsto β).eventually (ge_mem_nhds hδ)] with m hm hl h1 h2 hs ht
  obtain ⟨ℓ, hℓ, hlen, hdec⟩ := hb _ (softenedTime_pos hβ hm) ht
  have hscale := softened_length hm hl hβ hk hkβ h1 hs h.length_nonneg hℓ hlen
  have hcost := length_to_power (Nat.cast_pos.mpr hm) (zero_lt_one.trans_le hl) hk hscale h2
  exact softTail_of_decay hq hm h.constant_nonneg h.rate_pos hℓ hcost hdec


open IsingCurrent

/-- The finite uniform coefficient in (weakcollar). One power m⁴ pays
for the shell volume. The distance to the far endpoint is retained. -/
theorem collar_power {β B C : ℝ} {q m p : ℕ} (hm : 1 ≤ m)
    (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (htail : SoftTail β q m (p+4) B)
    (S : Finset Site) (j : bonds S → ℝ) (U : Finset S) (R : ℕ) (a y : S)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β) (hR : R ≤ m) (hq : m ≤ q * R)
    (hy : 2*R ≤ spinDistance S a y)
    (hU : ∀ z, spinDistance S a z ≤ R → z ∈ U) :
    correlation (spinGraph S) (soften j (windowCost (spinGraph S) U (crossingScale m)))
      (pair a y) * (1 + (spinDistance S a y : ℝ))^2 * (m : ℝ)^p ≤ 324 * B * C := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hshell : ShellMajorant (exp (-crossingScale m) * β) R (B / (m : ℝ)^(p+4)) := by
    intro v hv
    apply (le_div_iff₀ (by positivity : 0 < (m : ℝ)^(p+4))).mpr
    exact htail v (hv.symm ▸ hq)
  have hs := (crossingScale_pos hm).le
  have h := lattice_collar_bound S j β U (crossingScale m) R a y hj hβ hub hs hy hU
    hIR hC hshell (by positivity)
  have hcard : (2 * (R : ℝ) + 1)^4 ≤ (3 * (m : ℝ))^4 := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show 2*R+1 ≤ 3*m by omega)
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg hm'.le p)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ B / (m : ℝ)^(p+4) * (4*C) by positivity)) (pow_nonneg hm'.le p)).trans
  rw [pow_add]
  apply le_of_eq
  field_simp
  ring

/-- Uniform over all volumes, arbitrary bond reductions, translated
marks, and choices of a collar radius between m/q and m. -/
theorem eventually_weak_collar {β A B C c : ℝ} (h : SharpEnvelope β A B c)
    (hIR : InfraredMajorant β C) (hC : 0 ≤ C) {q : ℕ} (hq : 0 < q) (p : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (S : Finset Site) (j : bonds S → ℝ) (U : Finset S)
      (R : ℕ) (a y : S), (∀ e, 0 ≤ j e) → (∀ e, j e ≤ β) → R ≤ m → m ≤ q * R →
      2*R ≤ spinDistance S a y → (∀ z, spinDistance S a z ≤ R → z ∈ U) →
      correlation (spinGraph S) (soften j (windowCost (spinGraph S) U (crossingScale m)))
        (pair a y) * (1 + (spinDistance S a y : ℝ))^2 * (m : ℝ)^p ≤ 324 * B * C := by
  filter_upwards [eventually_ge_atTop 1, eventually_softTail h hq (p+4)] with m hm htail
  exact collar_power hm h.positive.le h.constant_nonneg hC hIR htail

end
end IsingLattice
