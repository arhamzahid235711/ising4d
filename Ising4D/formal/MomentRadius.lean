import Ising4D.formal.MomentLocal

/-!
# Lower moment scales from one ball of spin mass

If the spin mass inside a box of radius r is at most half of χ, each
even axial moment has size at least χ(r+1)^k/8. The proof sums the
four axial tests and uses only coordinate permutations. The infrared
envelope supplies such a radius of order √χ.
-/

namespace IsingLattice.Endpoint
noncomputable section
open Filter Finset Thermal
open scoped Topology

variable {β C : ℝ}

def SmallBall (β : ℝ) (r : ℕ) : Prop := ∑ x ∈ box r, G β x ≤ chi β / 2

theorem smallBall_ir (hβ : 0 ≤ β) (hIR : InfraredMajorant β C) (r : ℕ)
    (hr : C * (1+40*(r : ℝ)*((r:ℝ)+1)) ≤ chi β / 2) :
    SmallBall β r := (infrared_box hβ hIR r).trans hr

theorem scale_smallBall (hβ : 0 ≤ β) (hIR : InfraredMajorant β C) (hχ : 162*C ≤ chi β) :
    ∃ r : ℕ, SmallBall β r ∧ chi β ≤ 162*C*((r:ℝ)+1)^2 := by
  have hc : 1 ≤ C := by simpa [G_zero hβ] using hIR 0
  have hc' : 0 < C := zero_lt_one.trans_le hc
  let R := Real.sqrt (chi β / (162*C))
  let r := ⌊R⌋₊
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr ((one_le_div (by positivity)).mpr hχ)
  have h0 := zero_le_one.trans hr
  have he : 162*C*R^2 = chi β := by
    rw [show R^2 = chi β / (162*C) from Real.sq_sqrt
      (div_nonneg ((by positivity : 0 ≤ 162*C).trans hχ) (by positivity)),mul_div_cancel₀ _ (by positivity)]
  refine ⟨r,smallBall_ir hβ hIR r ?_,?_⟩
  · have hs : 1 + 40*(r:ℝ)*((r:ℝ)+1) ≤ 81*R^2 := by
      have hf : (r:ℝ) ≤ R := Nat.floor_le h0
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg r) hf 2
      nlinarith only [hr,hf,hsq,sq_nonneg (R-1)]
    linarith only [mul_le_mul_of_nonneg_left hs hc'.le,he]
  · exact he.symm.le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0 (Nat.lt_floor_add_one R).le 2) (by positivity))

theorem coord_abs_le (x : Site) (i : Fin 4) : |(x i : ℝ)| ≤ (maxRadius x : ℝ) := by
  have h : (x i).natAbs ≤ maxRadius x := le_sup (f := fun j => (x j).natAbs) (mem_univ i)
  rw [←Int.cast_abs, ←Int.cast_natAbs]
  exact_mod_cast h

theorem even_sum (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β)) (k : ℕ) :
    HasSum (fun x => (∑ j : Fin 4, coordinatePower j k x) * G β x) (4 * axialMoment i k β) := by
  have h (j : Fin 4) (_ : j ∈ univ) :
      HasSum (fun x => coordinatePower j k x * G β x) (axialMoment i k β) := by
    rw [axialMoment_relabel hβ i j]
    exact (axialMoment_summable hβ hs j k).hasSum
  have hh := hasSum_sum (s := univ) (f := fun j x => coordinatePower j k x * G β x) h
  simpa [sum_mul] using hh

theorem even_outside {x : Site} {r : ℕ} (hx : x ∉ box r) {k : ℕ} (hk : Even k) :
    ((r:ℝ)+1)^k ≤ ∑ j : Fin 4, coordinatePower j k x := by
  have h : ∃ j, r < (x j).natAbs := by
    by_contra! h
    exact hx (maxRadius_le.mp (Finset.sup_le fun j _ => h j))
  obtain ⟨j,hj⟩ := h
  have hh : (r:ℝ)+1 ≤ |(x j : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_natAbs]
    exact_mod_cast hj
  have h1 := pow_le_pow_left₀ (by positivity) hh k
  rw [←abs_pow,abs_of_nonneg (hk.pow_nonneg _)] at h1
  exact h1.trans (single_le_sum (f := fun k' => coordinatePower k' k x)
    (fun _ _ => hk.pow_nonneg _) (mem_univ j))

theorem axialMoment_lower (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β))
    {r k : ℕ} (hr : SmallBall β r) (hk : Even k) :
    ((r:ℝ)+1)^k * chi β ≤ 8 * axialMoment i k β := by
  let f := fun x => if x ∈ box r then G β x else 0
  have hzero (x) (hx : x ∉ box r) : f x = 0 := if_neg hx
  have hh : ∑' x, f x ≤ chi β / 2 := by
    rw [tsum_eq_sum hzero,sum_congr rfl (g := G β) (fun x hx => if_pos hx)]
    exact hr
  let A := ((r:ℝ)+1)^k
  have hA : 0 ≤ A := by positivity
  have hf := ((summable_of_ne_finset_zero hzero).hasSum.mul_left A).add (even_sum i hβ hs k)
  have hterm (x) : A * G β x ≤ A * f x + (∑ j : Fin 4, coordinatePower j k x) * G β x := by
    by_cases hx : x ∈ box r
    · rw [show f x = G β x from if_pos hx]
      exact le_add_of_nonneg_right (mul_nonneg
        (sum_nonneg fun _ _ => hk.pow_nonneg _) (G_nonneg hβ _))
    · rw [hzero x hx,mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right (even_outside hx hk) (G_nonneg hβ _)
  have h := hasSum_le hterm (hs.hasSum.mul_left A) hf
  change A * chi β ≤ A * (∑' x, f x) + _ at h
  change A * chi β ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left hh hA]

theorem m2_scale_lower (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β))
    (hIR : InfraredMajorant β C) (hχ : 162*C ≤ chi β) :
    chi β ≤ 1296*C*m2 i β := by
  obtain ⟨r,hr,hR⟩ := scale_smallBall hβ hIR hχ
  have hc : 0 ≤ C := (mul_nonneg (G_nonneg hβ _) (sq_nonneg _)).trans (hIR 0)
  have hu : ((r:ℝ)+1)^2 ≤ 8*m2 i β := by
    rw [m2,←mul_div_assoc,le_div_iff₀ (chi_pos hβ hs)]
    exact axialMoment_lower i hβ hs hr even_two
  exact hR.trans ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 162*C)).trans_eq (by ring))

end
end IsingLattice.Endpoint
