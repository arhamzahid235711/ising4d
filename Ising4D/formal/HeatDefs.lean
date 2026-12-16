import Ising4D.formal.SpinCosine

/-!
# A spatial measurement on a growing scale

The frequency convention is cos(k·x). The heat kernel below is in
four dimensions with time a and squared Euclidean displacement q.
The normalisation of heatMean is R² times the mesh average at mesh
width 1/R. No periodisation factor is inserted in the spatial sum.
-/

namespace IsingLattice.Spectral
noncomputable section
open Real Finset
open scoped Classical

def siteSquare (x : Site) := ∑ i : Fin 4, (x i:ℝ)^2

def heat (a q : ℝ) := (4*π*a)⁻¹ ^ 2 * exp (-q/(4*a))

def heatMean (β R M : ℝ) (x : Site) :=
  (∑' z : Site, G β z * heat (M^2)⁻¹ (siteSquare (z-x) / R^2)) / R^2

def regionTest (A : Finset Site) (z : Site) : ℝ := if z ∈ A then 1 else 0

def atScale (p : Frequency) (R : ℝ) : Frequency := fun i => p i / R

theorem siteSquare_nonneg (x : Site) : 0 ≤ siteSquare x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem heat_nonneg (a q : ℝ) : 0 ≤ heat a q := mul_nonneg (sq_nonneg _) (exp_pos _).le

theorem square_atScale (p : Frequency) (R : ℝ) : square (atScale p R) = square p / R^2 := by
  simp only [square,atScale,div_pow,div_eq_mul_inv,mul_pow,sum_mul,inv_pow]

end
end IsingLattice.Spectral
