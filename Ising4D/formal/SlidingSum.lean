import Ising4D.formal.SlidingPlanes

/-!
# Averaging the reflecting plane

A triangular distribution of integer planes has exactly the
finite-difference weights needed for double telescoping. This
argument never differentiates an asymptotic equivalent.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

def second (g : ℤ → ℝ) (h n : ℤ) := g (n+h) + g (n-h) - 2*g n

private theorem double_sum (f : ℕ → ℝ) (p : ℕ) :
    (∑ i ∈ range p, ∑ j ∈ range p,
      (f (i+j+2) + f (i+j) - 2*f (i+j+1))) = f 0 + f (p+p) - 2*f p := by
  let d (k : ℕ) := f (k+1)-f k
  have hs (i : ℕ) : (∑ j ∈ range p, (f (i+j+2) + f (i+j) - 2*f (i+j+1))) =
      d (i+p) - d i := by
    calc
      _ = ∑ j ∈ range p, (d (i+(j+1))-d (i+j)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [← Nat.add_assoc]
        unfold d
        ring
      _ = _ := by simpa using sum_range_sub (fun j => d (i+j)) p
  simp_rw [hs]
  rw [sum_sub_distrib]
  have hl : (∑ i ∈ range p, d (i+p)) = f (p+p) - f p := by
    simpa [d,Nat.add_right_comm] using sum_range_sub (fun i => f (i+p)) p
  have hr : (∑ i ∈ range p, d i) = f p - f 0 := sum_range_sub f p
  rw [hl,hr]
  ring

theorem plane_sum (g : ℤ → ℝ) (a h : ℤ) (p : ℕ) :
    (∑ i ∈ range p, ∑ j ∈ range p,
      second g h (a+((i:ℤ)+j+1)*h)) = g a + g (a+2*p*h) - 2*g (a+p*h) := by
  let f (k : ℕ) := g (a+k*h)
  calc
    _ = (∑ i ∈ range p, ∑ j ∈ range p, (f (i+j+2) + f (i+j) - 2*f (i+j+1))) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold second f
      push_cast
      rw [show a+((i:ℤ)+j+1)*h+h = a+((i:ℤ)+j+2)*h by ring,
          show a+((i:ℤ)+j+1)*h-h = a+((i:ℤ)+j)*h by ring]
    _ = _ := by
      rw [double_sum]
      simp [f,two_mul]

theorem reflected_second (g : ℤ → ℝ) (h t n : ℤ) :
    second g h (t-n) = second (fun i => g (t-i)) h n := by
  unfold second
  rw [show t-n+h = t-(n-h) by ring,show t-n-h = t-(n+h) by ring,add_comm]

/-- Each admissible plane supplies an upper bound. The average
costs only four endpoint values. The factor p² is an actual count
of pairs, even when different pairs use the same plane. -/
theorem plane_average {h t : ℤ} {q C : ℝ} (g : ℤ → ℝ)
    (hp : 0 < p) (hh : 0 < h) (ht : 4*(p:ℤ)*h ≤ t)
    (h₀ : ∀ k, 0 ≤ g k) (hC : ∀ k, (p:ℤ)*h ≤ k → g k ≤ C)
    (hb : ∀ n : ℤ, h ≤ n → h ≤ t-n → 2*q ≤ second g h n + second g h (t-n)) :
    (p:ℝ)^2*q ≤ 2*C := by
  let a := (p:ℤ)*h
  have hv : h ≤ a := le_mul_of_one_le_left hh.le (by exact_mod_cast hp)
  have ht' : 4*a ≤ t := by unfold a; linarith only [ht]
  have hw : 0 < a := hh.trans_le hv
  have hs := sum_le_sum (s := range p) (f := fun _ => ∑ _ ∈ range p, 2*q)
    (g := fun i : ℕ => ∑ j ∈ range p, (second g h (a+((i:ℤ)+j+1)*h) +
      second (fun k => g (t-k)) h (a+((i:ℤ)+j+1)*h))) (by
      intro i hi
      refine sum_le_sum fun j hj => ?_
      rw [← reflected_second]
      have hi' : (i:ℤ) < p := by exact_mod_cast mem_range.mp hi
      have hj' : (j:ℤ) < p := by exact_mod_cast mem_range.mp hj
      have hb' := mul_le_mul_of_nonneg_right
        (show (i:ℤ)+j+1 ≤ 2*p by omega) hh.le
      have hu : ((i:ℤ)+j+1)*h ≤ 2*a := by unfold a; linarith only [hb']
      apply hb
      · exact hv.trans (le_add_of_nonneg_right (by positivity))
      · omega)
  simp only [sum_add_distrib,plane_sum,sum_const,card_range,nsmul_eq_mul] at hs
  rw [show a+2*(p:ℤ)*h = 3*a by unfold a; ring] at hs
  linarith only [hs,hC a le_rfl,hC (3*a) (by omega),hC (t-a) (by omega),
    hC (t-3*a) (by omega),h₀ (a+p*h),h₀ (t-(a+p*h))]

end
end IsingLattice.Sliding
