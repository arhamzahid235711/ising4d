import Ising4D.formal.Reflection
import Ising4D.formal.MMS

/-!
# Signed pairs in spin reflection positivity

The estimate on a mixed form is deduced from the sum and the
difference of the two test functions. The mixed second difference
can have either sign. Pairs coinciding on a label are allowed.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

def delta (β : ℝ) (b x : Site) : ℝ := G β (x+b) + G β (x-b) - 2*G β x

def PairSide (R : LatticeMirror) (b x : Site) : Prop :=
  0 ≤ R.height (x+b) ∧ 0 ≤ R.height (x-b)

def Reverses (R : LatticeMirror) (b : Site) : Prop :=
  ∀ x, R.reflect (x+b) = R.reflect x - b ∧ R.reflect (x-b) = R.reflect x + b

def KernelSymm (R : LatticeMirror) (β : ℝ) : Prop :=
  ∀ x y, G β (R.reflect y - x) = G β (R.reflect x - y)

variable {R : LatticeMirror} {b x y : Site}

private def pairSite (b x : Site) (i : Bool) := if i then x+b else x-b

private def pairSign (i : Bool) : ℝ := if i then 1 else -1

private theorem expand_pair (h : Reverses R b) (x y : Site) (a c : ℝ) :
    (∑ i : Bool, ∑ j : Bool, (a*pairSign i)*(c*pairSign j)*
      G β (R.reflect (pairSite b y j)-pairSite b x i)) =
      a*c*delta β (b+b) (R.reflect y-x) := by
  simp only [Fintype.sum_bool,pairSite,pairSign,ite_true,Bool.false_eq_true,ite_false,
    (h y).1,(h y).2,delta]
  rw [show R.reflect y - b - (x+b) = R.reflect y-x-(b+b) by abel,
      show R.reflect y + b - (x+b) = R.reflect y-x by abel,
      show R.reflect y - b - (x-b) = R.reflect y-x by abel,
      show R.reflect y + b - (x-b) = R.reflect y-x+(b+b) by abel]
  ring

theorem pairs_positive (hR : R.Positive β) (h : Reverses R b)
    {ι : Type} (D : Finset ι) (a : ι → Site) (c : ι → ℝ)
    (hs : ∀ i ∈ D, PairSide R b (a i)) :
    0 ≤ ∑ i ∈ D, ∑ j ∈ D, c i*c j*delta β (b+b) (R.reflect (a j)-a i) := by
  let u (i : ι × Bool) := pairSite b (a i.1) i.2
  let w (i : ι × Bool) := c i.1 * pairSign i.2
  have hu : ∀ i ∈ D ×ˢ (univ : Finset Bool), 0 ≤ R.height (u i) := by
    rintro ⟨i,s⟩ hi
    have hx := hs i (mem_product.mp hi).1
    cases s
    · exact hx.2
    · exact hx.1
  refine (hR _ u w hu).trans (le_of_eq ?_)
  simp only [sum_product,u,w]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => expand_pair h _ _ _ _

theorem delta_symm (h : Reverses R b) (hs : KernelSymm R β) (x y : Site) :
    delta β (b+b) (R.reflect y-x) = delta β (b+b) (R.reflect x-y) := by
  have h₁ := hs (x+b) (y+b)
  have h₂ := hs (x-b) (y-b)
  rw [(h x).1,(h y).1,
      show R.reflect y-b-(x+b) = R.reflect y-x-(b+b) by abel,
      show R.reflect x-b-(y+b) = R.reflect x-y-(b+b) by abel] at h₁
  rw [(h x).2,(h y).2,
      show R.reflect y+b-(x-b) = R.reflect y-x+(b+b) by abel,
      show R.reflect x+b-(y-b) = R.reflect x-y+(b+b) by abel] at h₂
  rw [delta,delta,h₁,h₂,hs x y]

theorem mixed_bound (hR : R.Positive β) (h : Reverses R b) (hs : KernelSymm R β)
    (hx : PairSide R b x) (hy : PairSide R b y) :
    2*|delta β (b+b) (R.reflect y-x)| ≤
      delta β (b+b) (R.reflect x-x) + delta β (b+b) (R.reflect y-y) := by
  let a (i : Bool) := if i then x else y
  have ha : ∀ i ∈ univ, PairSide R b (a i) := by
    intro i _
    cases i
    · exact hy
    · exact hx
  have h₁ := pairs_positive hR h univ a (fun _ => 1) ha
  have h₂ := pairs_positive hR h univ a pairSign ha
  simp only [Fintype.sum_bool,a,pairSign,ite_true,Bool.false_eq_true,ite_false,
    delta_symm h hs y x] at h₁ h₂
  rcases le_total 0 (delta β (b+b) (R.reflect y-x)) with hg|hg
  · rw [abs_of_nonneg hg]; linarith only [h₂]
  · rw [abs_of_nonpos hg]; linarith only [h₁]

theorem mixed_origin (hR : R.Positive β) (h : Reverses R b) (hs : KernelSymm R β)
    (hx : PairSide R b 0) (hy : PairSide R b (R.reflect y)) :
    2*|delta β (b+b) y| ≤
      delta β (b+b) (R.reflect 0) + delta β (b+b) (y-R.reflect y) := by
  simpa only [R.twice y,sub_zero] using mixed_bound hR h hs hx hy

end
end IsingLattice.Sliding
