import Ising4D.formal.OutsideSource

/-!
# Labelled derivatives for the finite Ising generating function

A distinct label is used for each occurrence of a field derivative.
The map from labels to sites need not be injective. The coefficients
here use real fields, before changing to an imaginary field. The
power-set product implements the labelled Leibniz rule.
-/

namespace IsingCurrent.CJN

open CurrentSwitch
open scoped Classical
noncomputable section

variable {L E V : Type*}

def prod [DecidableEq L] (f h : Finset L → ℝ) (S : Finset L) : ℝ :=
  ∑ A ∈ S.powerset, f A * h (S \ A)

variable [DecidableEq V]

def mask (l : L → V) (S : Finset L) : Bits V := ∑ i ∈ S, site (l i)

variable [Fintype E]

def g (G : Bonds E V) (J : E → ℝ) (l : L → V) (S : Finset L) : ℝ :=
  correlation G J (mask l S)

def g₁ (G : Bonds E V) (J : E → ℝ) (l : L → V) (x : V) (S : Finset L) : ℝ :=
  correlation G J (site x + mask l S)

def g₂ (G : Bonds E V) (J : E → ℝ) (l : L → V) (x y : V) (S : Finset L) : ℝ :=
  correlation G J (pair x y + mask l S)

/-- Deletion removes the fields too. Even a pair of labels at one
deleted site forces zero, despite cancelling in the source mask. -/
def outside (G : Bonds E V) (J : E → ℝ) (l : L → V) (K : Set V) (S : Finset L) : ℝ :=
  if ∀ i ∈ S, l i ∉ K then g G (eraseSites G K J) l S else 0

end
end IsingCurrent.CJN
