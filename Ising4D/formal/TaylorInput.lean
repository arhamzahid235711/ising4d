import Ising4D.formal.CosineTaylor
import Ising4D.formal.PowerCuts

/-!
# Uniform small-frequency data for the Fourier response

The sixteenth moment obtained from the powered tests controls a fourth
moment by splitting at the square root of χ. Only a fourth moment and
a rate for D are needed to enter the Fourier evolution.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Endpoint Thermal FreeEndpoint
open scoped Topology

variable {β D H K I : ℝ}

/-- Squared Fourier radius measured in units of the susceptibility. -/
def scaled (k : Frequency) (β : ℝ) := square k * chi β

def TaylorEstimate (D A : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, ∀ k : Frequency,
    let s := scaled k (betaC-t)
    |ratio k (betaC-t) - (1-D*s/2)| ≤ A * (s + T t ^ (-(1:ℝ)/2)) * s

theorem scaled_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) :
    0 ≤ scaled k β := mul_nonneg (square_nonneg k) (chi_pos hβ hs).le

theorem fourth_pointwise (x : ℝ) {a : ℝ} (ha : 0 < a) :
    x^4 ≤ a^2 + x^16 / a^6 := by
  by_cases hx : x^4 ≤ a^2
  · exact hx.trans (le_add_of_nonneg_right (by positivity))
  have hp := pow_le_pow_left₀ (sq_nonneg a) (not_le.mp hx).le 3
  refine le_add_of_nonneg_of_le (sq_nonneg a) ((le_div_iff₀ (by positivity)).mpr ?_)
  convert mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ x^4) using 1 <;> ring

theorem fourth_from_sixteenth (hβ : 0 ≤ β) (hs : Summable (G β)) (i : Fin 4) :
    axialMoment i 4 β ≤ chi β ^ 3 + axialMoment i 16 β / chi β ^ 6 := by
  have hc := chi_pos hβ hs
  have h := (hs.hasSum.mul_left (chi β ^ 2)).add
    ((axialMoment_summable hβ hs i 16).hasSum.div_const (chi β^6))
  rw [show chi β^3 = chi β^2 * chi β by ring]
  refine hasSum_le ?_ (axialMoment_summable hβ hs i 4).hasSum h
  intro x
  rw [coordinatePower,coordinatePower,mul_div_right_comm,←add_mul]
  exact mul_le_mul_of_nonneg_right (fourth_pointwise _ hc) (G_nonneg hβ x)

theorem fourth_bound (hβ : 0 < β) (hs : Summable (G β)) (i : Fin 4) (hH : 0 ≤ H)
    (hD : spatialD i β ≤ D) (hm : m16 i β ≤ H * m2 i β ^ 8) :
    axialMoment i 4 β ≤ (1+H*D^8) * chi β ^ 3 := by
  have hc := chi_pos hβ.le hs
  have h2 : m2 i β ≤ D * chi β := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hD hc.le)
    unfold m2 spatialD
    field_simp
    ring
  have hh := hm.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (m2_pos hβ hs i).le h2 8) hH)
  rw [m16,div_le_iff₀ hc] at hh
  refine (fourth_from_sixteenth hβ.le hs i).trans ?_
  rw [add_mul,one_mul]
  refine add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr (hh.trans_eq ?_))
  ring

theorem scaled_taylor (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) (i : Fin 4)
    (h4 : axialMoment i 4 β ≤ H * chi β ^ 3) :
    |ratio k β - (1 - spatialD i β * scaled k β / 2)| ≤ 48 * H * scaled k β ^ 2 := by
  have hc := chi_pos hβ hs
  have he : ratio k β - (1 - spatialD i β * scaled k β / 2) =
      (spinTransform k β - (chi β - square k * axialMoment i 2 β / 2)) / chi β := by
    unfold ratio spatialD scaled
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hc,div_le_iff₀ hc]
  exact (transform_taylor hβ hs k i).trans
    ((mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 48 * square k ^ 2)).trans_eq
      (by unfold scaled; ring))

theorem taylor_estimate (i : Fin 4) (hH : 0 ≤ H) (hD : 0 < D)
    (hd : Rate (fun t => spatialD i (betaC-t)) D (1/2))
    (hm : ∀ᶠ t in 𝓝[>] 0, m16 i (betaC-t) ≤ H * m2 i (betaC-t)^8) :
    ∃ A, 0 < A ∧ TaylorEstimate D A := by
  have hu := (hd.tendsto (by norm_num)).eventually_lt_const (lt_add_one D)
  obtain ⟨K,hK,hk⟩ := hd
  let M := 1 + H*(D+1)^8
  have hM : 0 < M := by positivity
  refine ⟨48*M+K,by positivity,?_⟩
  filter_upwards [hu,hm,hk,eventual_logSize_lower ordered_nonempty] with t hdt hmt hkt he k
  have hb := sub_pos.mpr he.2.1
  have hs := summable_of_lt_betaC hb.le (sub_lt_self _ he.1)
  have ht := zero_lt_one.trans_le he.2.2.1
  have hx := scaled_nonneg hb.le hs k
  have h4 := fourth_bound hb hs i hH hdt.le hmt
  have h1 := scaled_taylor hb.le hs k i h4
  have h2 := mul_le_mul_of_nonneg_right hkt hx
  rw [←abs_of_nonneg hx,←abs_mul] at h2
  rw [abs_of_nonneg hx] at h2
  change |spatialD i (betaC-t) - D| ≤ _ at hkt
  dsimp only
  rw [neg_div]
  change |ratio k (betaC-t) - (1-D*scaled k (betaC-t)/2)| ≤ _
  let s := scaled k (betaC-t)
  have h3 : 0 ≤ (48*M+K/2) * T t ^ (-(1/2:ℝ)) * s + K * s^2 := by
    unfold s
    positivity
  change |ratio k (betaC-t) - (1 - spatialD i (betaC-t) * s / 2)| ≤ 48 * M * s ^ 2 at h1
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2,h3])

theorem taylor_of_cuts (i : Fin 4) (h : PowerCuts i I K) :
    ∃ D A, 0 < D ∧ 0 < A ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧ TaylorEstimate D A := by
  obtain ⟨D,hD,hd⟩ := spatialD_of_cuts i h
  have hp := productConst_nonneg
  obtain ⟨A,hA,ht⟩ := taylor_estimate i (H := (productConst+1) * 2^8) (by positivity)
    hD hd (moment16_of_cuts i h)
  exact ⟨D,A,hD,hA,hd,ht⟩

end
end IsingLattice.Spectral
