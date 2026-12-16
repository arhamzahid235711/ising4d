import Ising4D.formal.Plane

/-!
# Reflection positivity for signed sums of spins

The labels need not be distinct as points of the lattice. A label
on the fixed plane is permitted. The mirror is oriented so that
the testing half-space consists of points of nonnegative height.
-/

namespace IsingLattice
namespace LatticeMirror

def Positive (R : LatticeMirror) (β : ℝ) : Prop :=
  ∀ {ι : Type} (D : Finset ι) (a : ι → Site) (c : ι → ℝ),
  (∀ i ∈ D, 0 ≤ R.height (a i)) →
  0 ≤ ∑ i ∈ D, ∑ j ∈ D, c i * c j * G β (R.reflect (a j) - a i)

end LatticeMirror
end IsingLattice
