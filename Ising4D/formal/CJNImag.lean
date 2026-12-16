import Ising4D.formal.CJNLeibniz

/-!
# Putting in the imaginary-field signs

F is the normalized spin jet at imaginary field and B is the
corresponding normalized numerator for two marked spins. The
cleared switch now has a plus sign between the two products.
-/

namespace IsingCurrent.CJN
noncomputable section
open CurrentSwitch Finset Jet
open scoped Classical
variable {V E : Type*} (G : Bonds E V) [Fintype E] [DecidableEq V] (J : E → ℝ)

def F : Jet V := rot 0 (realJet G J)
def B (x y : V) : Jet V := -D y (D x (F G J))
def outsideF (K : Set V) : Jet V := keep K (F G (eraseSites G K J))

theorem F_nil (hJ : ∀ e, 0 ≤ J e) : F G J [] = 1 := by
  simp [F,rot_val,realJet_nil G J hJ]

theorem F_sym : Sym (F G J) := (realJet_sym G J).rotated 0

theorem B_symm (x y : V) : B G J x y = B G J y x := by
  unfold B
  rw [(F_sym G J).comm x y]

theorem B_val (x y : V) (w : List V) :
    B G J x y w = (-1 : ℝ)^(w.length/2) * correlation G J (pair x y + wordMask w) := by
  rw [B,val_neg,D_val,D_val,F,rot_val,realJet_pair]
  simp only [List.length_cons,add_zero]
  rw [show (w.length+1+1)/2 = w.length/2+1 by omega,pow_succ]
  ring

theorem B_nil (x y : V) : B G J x y [] = correlation G J (pair x y) := by
  simp [B_val]

theorem outsideF_nil (K : Set V) (hJ : ∀ e, 0 ≤ J e) : outsideF G J K [] = 1 := by
  rw [outsideF,keep_nil,F_nil _ _ (eraseSites_nonneg G K J hJ)]

variable [Fintype V]

theorem F_parity : Parity 0 (F G J) := (realJet_parity G J).rotated

theorem rot_out (K : Set V) :
    rot 0 (realOut G J K * realOut G J K) = outsideF G J K * outsideF G J K := by
  have h : Parity 0 (realOut G J K) := (realJet_parity G _).keep_of K
  rw [show rot 0 (realOut G J K * realOut G J K) =
       rot 0 (realOut G J K) * rot 0 (realOut G J K) from rot_mul h h]
  simp only [outsideF,realOut,F,keep_rot]

theorem signed_cjn (x y : V) (hJ : ∀ e, 0 ≤ J e) :
    B G J x y * F G J + D x (F G J) * D y (F G J) =
      ∑ K : Set V, C (clusterMass G J x y K) * (outsideF G J K * outsideF G J K) := by
  have he := congrArg (rot 2) (jet_cjn G J x y hJ)
  have hf := realJet_parity G J
  have h₁ : rot 2 (D y (D x (realJet G J)) * realJet G J) =
      D y (D x (F G J)) * F G J := by
    rw [F,D_rot,D_rot]
    exact rot_mul ((hf.deriv x).deriv y) hf
  have h₂ : rot 2 (D x (realJet G J) * D y (realJet G J)) =
      D x (F G J) * D y (F G J) := by
    rw [F,D_rot,D_rot]
    exact rot_mul (hf.deriv x) (hf.deriv y)
  rw [rot_sub,h₁,h₂,show (2:ℕ) = 0+2 from rfl,rot_two] at he
  simp only [rot_sum,rot_scale,rot_out] at he
  calc
    _ = -(D y (D x (F G J)) * F G J - D x (F G J) * D y (F G J)) := by unfold B; ring
    _ = _ := by rw [he,neg_neg]

end
end IsingCurrent.CJN
