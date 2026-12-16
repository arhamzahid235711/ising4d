import Ising4D.formal.HeatDefs
import Ising4D.formal.PalmBubbleTail
import Ising4D.formal.InfraredShell

/-!
# A spin convolution with separated centres

Balance the inner spin mass L²/R² against the exterior χ/L²
at L² close to R√χ. One displacement has size at least R/4.
If the other is inside the auxiliary box, charge its whole spin
mass there. Otherwise keep the whole row of the first one.
-/

namespace IsingLattice.Spectral

noncomputable section

open Real Finset PalmEstimate
open scoped Classical

variable {β R D I : ℝ} {m : ℕ}

def separateRow (β R D I : ℝ) (m : ℕ) (x : Site) : ℝ :=
  16*I/R^2 * (if x ∈ box m then G β x else 0) + I/D * G β x

theorem separate_nonneg (hβ : 0 ≤ β) (hi : 0 ≤ I) (hd : 0 < D) (R : ℝ) (m : ℕ) (x : Site) :
    0 ≤ separateRow β R D I m x := by
  have hx := G_nonneg hβ x
  unfold separateRow
  split <;> positivity

theorem separate_side (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (hi : 0 ≤ I)
    (hr : 0 < R) (hd : 0 < D) (hm : D ≤ ((m:ℝ)+1)^2) (x y : Site)
    (hx : R ≤ 4*(maxRadius x:ℝ)) :
    G β x * G β y ≤ separateRow β R D I m x + separateRow β R D I m y := by
  have hn := G_nonneg hβ x
  have hn' := G_nonneg hβ y
  by_cases hy : y ∈ box m
  · have he : G β x ≤ 16*I/R^2 := by
      rw [le_div_iff₀ (by positivity)]
      have h₁ := pow_le_pow_left₀ hr.le
        (hx.trans (show 4*(maxRadius x:ℝ) ≤ 4*(1+(maxRadius x:ℝ)) by linarith)) 2
      linarith only [mul_le_mul_of_nonneg_left h₁ hn,hir x]
    refine le_trans ?_ (le_add_of_nonneg_left (separate_nonneg hβ hi hd R m x))
    rw [separateRow,if_pos hy]
    exact (mul_le_mul_of_nonneg_right he hn').trans (le_add_of_nonneg_right (by positivity))
  have he : G β y ≤ I/D := by
    have hl : m < maxRadius y := lt_of_not_ge (mt maxRadius_le.mp hy)
    have h₁ : D ≤ (1+(maxRadius y:ℝ))^2 := by
      refine hm.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      linarith only [Nat.cast_lt (α:=ℝ) |>.mpr hl]
    rw [le_div_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left h₁ hn').trans (hir y)
  refine le_trans ?_ (le_add_of_nonneg_right (separate_nonneg hβ hi hd R m y))
  rw [mul_comm,separateRow]
  exact (mul_le_mul_of_nonneg_right he hn).trans (le_add_of_nonneg_left (by split <;> positivity))

theorem separate_row_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hi : 0 ≤ I) (hr : 0 < R) (hχ : 0 < chi β) (hm : 1 ≤ m)
    (hl : (m:ℝ)^2 ≤ R*√(chi β)) :
    Summable (separateRow β R (R*√(chi β)) I m) ∧
      (∑' x, separateRow β R (R*√(chi β)) I m x) ≤
        (1296*I^2+I)*√(chi β)/R := by
  let f := fun x => if x ∈ box m then G β x else 0
  have hf : HasSum f (∑ x ∈ box m, G β x) := by
    have he : (∑ x ∈ box m, G β x) = ∑ x ∈ box m, f x :=
      sum_congr rfl fun x hx => (if_pos hx).symm
    rw [he]
    exact hasSum_sum_of_ne_finset_zero fun x hx => if_neg hx
  have h := (hf.mul_left (16*I/R^2)).add (hs.hasSum.mul_left (I/(R*√(chi β))))
  refine ⟨h.summable,h.tsum_eq.trans_le ?_⟩
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hz : 1+40*(m:ℝ)*(m+1) ≤ 81 * (m:ℝ)^2 := by nlinarith only [hu]
  have hk := (infrared_box hβ hir m).trans
    (mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left hl (by norm_num))) hi)
  refine (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 16*I/R^2)) le_rfl).trans_eq ?_
  change _ + _ * chi β = _
  have hw := Real.sqrt_pos_of_pos hχ
  have hh := Real.sq_sqrt hχ.le
  field_simp
  linarith only [congrArg (fun u => I*R^3*u) hh]

theorem separated_convolution :
    ∃ C : ℝ, 0 < C ∧ ∀ (β R : ℝ), 0 ≤ β → β < betaC → 4 ≤ R → R^2 ≤ chi β →
      ∀ z : Site, R ≤ 2*(maxRadius z:ℝ) →
      (∑' x : Site, G β x * G β (x-z)) ≤ C*√(chi β)/R := by
  have hi := irCost_pos
  refine ⟨2*(1296*irCost^2+irCost),by positivity,?_⟩
  intro β R hβ hbc hr hχ z hz
  have hs := summable_of_lt_betaC hβ hbc
  have hir : InfraredMajorant β irCost := Sliding.infrared_at hβ hbc.le
  have hp : 0 < R := by linarith only [hr]
  have hg := chi_pos hβ hs
  have hu : R ≤ √(chi β) := (Real.le_sqrt hp.le hg.le).mpr hχ
  let D := R*√(chi β)
  let m := ⌊√D⌋₊
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith only [hr])
    (by linarith only [hr,hu])
  have hd' := zero_lt_one.trans_le hd
  have hm : 1 ≤ m := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr hd)
  have hl : (m:ℝ)^2 ≤ D :=
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.sqrt_nonneg D)) 2).trans_eq
      (Real.sq_sqrt hd'.le)
  have hh : D ≤ ((m:ℝ)+1)^2 :=
    (Real.sq_sqrt hd'.le).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.lt_floor_add_one _).le 2)
  let F := separateRow β R D irCost m
  obtain ⟨hf,hF⟩ := separate_row_sum hβ hs hir hi.le hp hg hm hl
  have h₁ : Summable (fun x => F (x-z)) := (Equiv.subRight z).summable_iff.mpr hf
  have h₂ : (∑' x, F (x-z)) = ∑' x, F x := (Equiv.subRight z).tsum_eq F
  have he (x : Site) : G β x * G β (x-z) ≤ F x + F (x-z) := by
    by_cases hx : R ≤ 4*(maxRadius x:ℝ)
    · exact separate_side hβ hir hi.le hp hd' hh _ _ hx
    rw [mul_comm,add_comm]
    apply separate_side hβ hir hi.le hp hd' hh
    have ht := maxRadius_triangle 0 x z
    rw [sub_zero,sub_zero,maxRadius_symm z x] at ht
    have hv : (maxRadius z:ℝ) ≤ maxRadius x + (maxRadius (x-z):ℝ) := by exact_mod_cast ht
    linarith only [hx,hv,hz]
  have hw : Summable (fun x => F x + F (x-z)) := hf.add h₁
  have hn := Summable.of_nonneg_of_le
    (fun x => mul_nonneg (G_nonneg hβ x) (G_nonneg hβ (x-z))) he hw
  refine (hn.tsum_le_tsum he hw).trans ?_
  rw [Summable.tsum_add (show Summable F from hf) h₁,h₂]
  exact (add_le_add hF hF).trans_eq (by ring)

end
end IsingLattice.Spectral
