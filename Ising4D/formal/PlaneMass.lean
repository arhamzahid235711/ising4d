import Ising4D.formal.SpinOrder
import Ising4D.formal.SpinCosine

/-!
# Variation along a coordinate and the central hyperplane

A spin row truncated to a box is unimodal on every coordinate line.
Summing the absolute first difference gives twice the mass on the
central slice. In four dimensions the pointwise infrared envelope
therefore gives a linear bound in the box radius.
-/

namespace IsingLattice.Spectral
noncomputable section
open Finset

def slice (i : Fin 4) (n : ℕ) := (box n).filter fun x => x i = 0

theorem slice_card (i : Fin 4) (n : ℕ) : (slice i n).card = (2*n+1)^3 := by
  let f := fun j : Fin 4 => if j = i then ({0} : Finset ℤ) else Icc (-(n:ℤ)) (n:ℤ)
  have hs : slice i n = Fintype.piFinset f := by
    ext x
    simp only [slice,mem_filter,mem_box,Fintype.mem_piFinset,f]
    constructor
    · rintro ⟨hx,hi⟩ j
      by_cases h : j = i
      · simp [h,hi]
      · simpa [h] using hx j
    · intro h
      have hi : x i = 0 := by simpa using h i
      refine ⟨fun j => ?_,hi⟩
      by_cases he : j = i
      · subst j
        omega
      · simpa [he] using h j
  rw [hs,Fintype.card_piFinset,←prod_erase_mul _ _ (mem_univ i)]
  have he (j) (hj : j ∈ univ.erase i) : (f j).card = 2*n+1 := by
    rw [show f j = Icc (-(n:ℤ)) (n:ℤ) from if_neg (mem_erase.mp hj).1,Int.card_Icc]
    omega
  rw [prod_congr rfl he,prod_const,card_erase_of_mem (mem_univ i)]
  simp [f]

theorem slice_mono (i : Fin 4) {m n : ℕ} (h : m ≤ n) : slice i m ⊆ slice i n :=
  filter_subset_filter _ (box_mono h)

theorem slice_shell_card (i : Fin 4) (n : ℕ) :
    ((slice i (n+1) \ slice i n).card : ℝ) ≤ 26*((n:ℝ)+1)^2 := by
  have h := slice_mono i (Nat.le_succ n)
  rw [card_sdiff h,Nat.cast_sub (card_le_card h),slice_card,slice_card]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

variable {β I : ℝ}

theorem outside_plus (hβ : 0 ≤ β) (hir : InfraredMajorant β I) {n : ℕ} {x : Site}
    (hx : x ∉ box n) : G β x ≤ I / ((n:ℝ)+1)^2 := by
  have hr : (n:ℝ)+1 ≤ 1 + (maxRadius x:ℝ) := by
    have h := lt_of_not_ge (mt maxRadius_le.mp hx)
    exact_mod_cast (show n+1 ≤ 1+maxRadius x by omega)
  exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hr 2) (G_nonneg hβ _)).trans (hir x))

theorem slice_shell (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (i : Fin 4) (n : ℕ) :
    (∑ x ∈ slice i (n+1) \ slice i n, G β x) ≤ 26*I := by
  have hi := zero_le_one.trans (hir.one_le hβ)
  have hx (x) (h : x ∈ slice i (n+1) \ slice i n) : G β x ≤ I / ((n:ℝ)+1)^2 := by
    refine outside_plus hβ hir ?_
    exact fun he => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨he,(mem_filter.mp (mem_sdiff.mp h).1).2⟩)
  refine (sum_le_sum hx).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (slice_shell_card i n)
    (by positivity : 0 ≤ I / ((n:ℝ)+1)^2)).trans_eq (by field_simp; ring)

theorem slice_mass (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (i : Fin 4) (n : ℕ) :
    (∑ x ∈ slice i n, G β x) ≤ 26*I*((n:ℝ)+1) := by
  induction n with
  | zero =>
    have hh := sum_le_sum_of_subset_of_nonneg (f := G β) (filter_subset (fun x : Site => x i = 0)
      (box 0)) (fun x _ _ => G_nonneg hβ x)
    have h := hh.trans (infrared_box hβ hir 0)
    norm_num at h ⊢
    unfold slice
    linarith only [h,hir.one_le hβ]
  | succ n ih =>
    rw [←sum_sdiff (slice_mono i (Nat.le_succ n))]
    exact (add_le_add (slice_shell hβ hir i n) ih).trans_eq (by push_cast; ring)

/-- Spatial truncation of the full spin law. The spins themselves are
not put in a new finite volume. -/
def truncRow (β : ℝ) (n : ℕ) (x : Site) := if x ∈ box n then G β x else 0

theorem trunc_order (hβ : 0 ≤ β) (n : ℕ) {x y : Site}
    (h : ∀ j, (x j).natAbs ≤ (y j).natAbs) : truncRow β n y ≤ truncRow β n x := by
  unfold truncRow
  by_cases hy : y ∈ box n
  · have hx : x ∈ box n := by
      refine mem_box.mpr fun j => ?_
      have hh := mem_box.mp hy j
      have h' := h j
      omega
    simpa only [if_pos hy,if_pos hx] using G_order hβ h
  rw [if_neg hy]
  split
  · exact G_nonneg hβ _
  · exact le_rfl

theorem trunc_series (β : ℝ) (n : ℕ) (f : Site → ℝ) :
    Summable (fun x => f x * truncRow β n x) :=
  summable_of_ne_finset_zero (s := box n) (fun x hx => by simp [truncRow,hx])

theorem reindex_difference (β : ℝ) (n : ℕ) (e : Site) (f : Site → ℝ) :
    ∑' x, f x * (truncRow β n x - truncRow β n (x+e)) =
      ∑' x, (f x-f (x-e)) * truncRow β n x := by
  have h := trunc_series β n f
  have h' := trunc_series β n (fun x => f (x-e))
  have hh : Summable (fun x => f x * truncRow β n (x+e)) := by
    simpa [Function.comp_def] using ((Equiv.addRight e).summable_iff.mpr h')
  simp only [mul_sub,sub_mul]
  rw [h.tsum_sub hh,h.tsum_sub h']
  congr 1
  rw [← (Equiv.addRight e).tsum_eq (fun x => f (x-e) * truncRow β n x)]
  simp

theorem variation (hβ : 0 ≤ β) (i : Fin 4) (n : ℕ) :
    ∑' x, |truncRow β n x - truncRow β n (x+step i)| =
      2 * ∑ x ∈ slice i n, G β x := by
  let s := fun x : Site => if 0 ≤ x i then (1:ℝ) else -1
  have he (x : Site) : |truncRow β n x - truncRow β n (x+step i)| =
      s x * (truncRow β n x - truncRow β n (x+step i)) := by
    by_cases h : 0 ≤ x i
    · have ha : truncRow β n (x+step i) ≤ truncRow β n x := by
        apply trunc_order hβ
        intro j
        by_cases hj : j=i <;> simp [step,hj]
        omega
      simp [s,h,abs_of_nonneg (sub_nonneg.mpr ha)]
    · have ha : truncRow β n x ≤ truncRow β n (x+step i) := by
        apply trunc_order hβ
        intro j
        by_cases hj : j=i <;> simp [step,hj]
        omega
      simp [s,h,abs_of_nonpos (sub_nonpos.mpr ha)]
  simp_rw [he]
  rw [reindex_difference,tsum_eq_sum (s := box n) (fun x hx => by simp [truncRow,hx]),
    slice,sum_filter,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [s,Pi.sub_apply,step_self,truncRow,if_pos hx]
  split_ifs <;> first | omega | ring

end
end IsingLattice.Spectral
