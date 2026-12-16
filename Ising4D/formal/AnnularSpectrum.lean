import Ising4D.formal.CubicRows
import Ising4D.formal.TaylorInput

/-!
# High frequencies of a spatial annulus

One summation by parts on a full coordinate line uses the exact
variation identity, including the boundary of the spatial box.
The estimate is uniform up to the edges of the Fourier cell.
-/

namespace IsingLattice.Spectral
noncomputable section
open Finset

def zone : Set Frequency := Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)

theorem mem_zone {k : Frequency} : k ∈ zone ↔ ∀ i, |k i| ≤ Real.pi := by
  constructor
  · exact fun h i => abs_le.mpr ⟨h.1 i,h.2 i⟩
  · exact fun h => ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

theorem sine_local {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : x ≤ 2 * Real.sin x := by
  have h := (abs_le.mp (Real.sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx]))).1
  rw [abs_of_nonneg hx] at h
  have h3 : x^3 ≤ x := by simpa using (pow_le_pow_of_le_one hx hu (by norm_num : (1:ℕ) ≤ 3))
  have h4 : x^4 ≤ x := by simpa using (pow_le_pow_of_le_one hx hu (by norm_num : (1:ℕ) ≤ 4))
  linarith only [hx,h,h3,h4]

theorem sine_cell {x : ℝ} (hx : |x| ≤ Real.pi) :
    |x| ≤ (4+2*Real.pi) * |Real.sin (x/2)| := by
  have he : |Real.sin (x/2)| = |Real.sin (|x|/2)| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg_div,Real.sin_neg,abs_neg]
  rw [he]
  have hp := Real.pi_pos
  by_cases h : |x|/2 ≤ 1
  · have h1 := (sine_local (by positivity : 0 ≤ |x|/2) h).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    linarith only [h1,mul_nonneg hp.le (abs_nonneg (Real.sin (|x|/2)))]
  · have h1 := (sine_local zero_le_one le_rfl).trans
      (mul_le_mul_of_nonneg_left ((Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [hp]) (by linarith only [hx]) (not_le.mp h).le).trans
        (le_abs_self _)) (by norm_num))
    linarith only [hx,mul_le_mul_of_nonneg_left h1 hp.le,abs_nonneg (Real.sin (|x|/2))]

theorem sine_difference (k : Frequency) (i : Fin 4) (x : Site) :
    Real.sin (phase k x + k i/2) - Real.sin (phase k (x-step i) + k i/2) =
      2*Real.sin (k i/2) * wave k x := by
  rw [phase_sub,phase_step,show phase k x - k i + k i/2 = phase k x - k i/2 by ring,
    Real.sin_add,Real.sin_sub,wave]
  ring

theorem sine_transform (β : ℝ) (n : ℕ) (k : Frequency) (i : Fin 4) :
    ∑' x, Real.sin (phase k x + k i/2) * (truncRow β n x - truncRow β n (x+step i)) =
      2*Real.sin (k i/2) * spectrum (truncRow β n) k := by
  rw [reindex_difference,spectrum,←tsum_mul_left]
  exact tsum_congr fun x => by rw [sine_difference,mul_assoc]

variable {β I W : ℝ} {m n : ℕ} {k : Frequency}

theorem sine_transform_bound (hβ : 0 ≤ β) (i : Fin 4) (n : ℕ) (k : Frequency) :
    |Real.sin (k i/2)| * |spectrum (truncRow β n) k| ≤ ∑ x ∈ slice i n, G β x := by
  let d := fun x => truncRow β n x - truncRow β n (x+step i)
  let f := fun x => Real.sin (phase k x + k i/2)
  have h1 : Summable d := by
    have ht := (Equiv.addRight (step i)).summable_iff.mpr (trunc_summable β n)
    exact (trunc_summable β n).sub ht
  have h2 (x : Site) : ‖f x * d x‖ ≤ |d x| := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have h3 := IsingCurrent.summable_real_norm (Summable.of_norm_bounded _ h1.abs h2)
  have hb := (norm_tsum_le_tsum_norm h3).trans (h3.tsum_le_tsum h2 h1.abs)
  unfold f d at hb
  rw [sine_transform,variation hβ,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  linarith only [hb]

def lineConst (I : ℝ) := 26*(4+2*Real.pi)*I

theorem lineConst_nonneg (hI : 0 ≤ I) : 0 ≤ lineConst I := by
  unfold lineConst
  have h := Real.pi_pos
  positivity

theorem box_transform_bound (hβ : 0 ≤ β) (hir : InfraredMajorant β I)
    (hk : k ∈ zone) (i : Fin 4) (n : ℕ) :
    |k i| * |spectrum (truncRow β n) k| ≤ lineConst I * ((n:ℝ)+1) := by
  refine (mul_le_mul_of_nonneg_right (sine_cell (mem_zone.mp hk i)) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  have hp := Real.pi_pos
  exact (mul_le_mul_of_nonneg_left ((sine_transform_bound hβ i n k).trans
    (slice_mass hβ hir i n)) (by positivity : 0 ≤ 4+2*Real.pi)).trans_eq (by unfold lineConst; ring)

theorem annular_transform_bound (hβ : 0 ≤ β) (hir : InfraredMajorant β I)
    (hk : k ∈ zone) (i : Fin 4) (hm : m ≤ n) :
    |k i| * |spectrum (annularRow β m n) k| ≤ 2 * lineConst I * ((n:ℝ)+1) := by
  have hi := lineConst_nonneg (zero_le_one.trans (hir.one_le hβ))
  rw [annular_transform]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans ?_
  rw [mul_add]
  have he : (m:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hm
  linarith only [box_transform_bound hβ hir hk i m,box_transform_bound hβ hir hk i n,
    mul_le_mul_of_nonneg_left he hi]

theorem large_coordinate (hχ : 0 ≤ chi β) (hk : W^10 < scaled k β) :
    ∃ i, W^5 < 2 * Real.sqrt (chi β) * |k i| := by
  by_contra! h
  have hu (i) (_ : i ∈ univ) : 4 * chi β * k i ^ 2 ≤ W^10 := by
    have hh := pow_le_pow_left₀ (by positivity) (h i) 2
    rw [mul_pow,mul_pow,Real.sq_sqrt hχ,sq_abs] at hh
    exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
  have hs := sum_le_sum hu
  rw [←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold scaled square at hk
  norm_num at hs
  linarith only [hs,hk]

/-- The chosen outer radius is at most twice √χ W.
The inner radius can be arbitrary in this estimate. -/
theorem annular_high (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hk : k ∈ zone) (hW : 0 < W) (hfreq : W^10 < scaled k β)
    (hm : m ≤ n) (hn : (n:ℝ)+1 ≤ 2 * Real.sqrt (chi β) * W) :
    |spectrum (annularRow β m n) k| ≤ 8 * lineConst I * chi β / W^4 := by
  have hc := chi_pos hβ hs
  have hi := lineConst_nonneg (zero_le_one.trans (hir.one_le hβ))
  obtain ⟨i,hi'⟩ := large_coordinate hc.le hfreq
  have hx := (annular_transform_bound hβ hir hk i hm).trans
    (mul_le_mul_of_nonneg_left hn (by positivity))
  have h1 := mul_le_mul_of_nonneg_right hi'.le (abs_nonneg (spectrum (annularRow β m n) k))
  rw [mul_assoc] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hW
  refine (le_of_eq ?_).trans (h2.trans_eq ?_)
  · ring
  · have he := Real.sq_sqrt hc.le
    linear_combination (8 * lineConst I * W) * he

end
end IsingLattice.Spectral
