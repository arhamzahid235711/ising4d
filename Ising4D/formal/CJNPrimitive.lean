import Ising4D.formal.CJNPositive
import Ising4D.formal.CJNParity
import Ising4D.formal.CJNRules

/-!
# A symmetric primitive for the negative logarithmic derivative

Specify the primitive by its constant term and all its first
derivatives. Equality of mixed derivatives gives symmetry in every
label, including the chosen first occurrence. This realizes the
coefficient input for the labelled partition argument.
-/

namespace IsingCurrent.CJN
noncomputable section
open CurrentSwitch Finset Jet
open scoped Classical
variable {V E : Type*} (G : Bonds E V) [Fintype E] [DecidableEq V] (J : E → ℝ)

def phi : Jet V := ⟨fun w => match w with
  | [] => 0
  | x :: u => L G J x u⟩

@[simp] theorem phi_nil : phi G J [] = 0 := rfl

theorem phi_cons (x : V) (w : List V) : phi G J (x::w) = L G J x w := rfl

theorem D_phi (x : V) : D x (phi G J) = L G J x := rfl

theorem phi_sym (hJ : ∀ e, 0 ≤ J e) : Sym (phi G J) := by
  intro u v h
  induction h with
  | nil => rfl
  | cons x h _ => exact L_sym G J x h
  | swap x y w => exact congrArg (fun f : Jet V => f w) (D_L_symm G J y x hJ)
  | trans _ _ ih ih' => exact ih.trans ih'

variable [Fintype V]

theorem phi_parity (w : List V) (hw : ¬Even w.length) : phi G J w = 0 := by
  have hp (x : V) : Parity 1 (L G J x) :=
    ((F_parity G J).deriv x).neg.mul (F_parity G J).inv
  cases w with
  | nil => exact phi_nil G J
  | cons x w =>
    apply hp x w
    rwa [List.length_cons,Nat.even_iff] at hw

theorem phi_nonneg (hJ : ∀ e, 0 ≤ J e) (w : List V) : 0 ≤ phi G J w := by
  cases w with
  | nil => exact le_rfl
  | cons x w => exact (positive G w.length J hJ).1 x w le_rfl

theorem split_phi (hJ : ∀ e, 0 ≤ J e) (x y : V) (w : List V) (hw : w ≠ []) :
    phi G J (x::y::w) ≤ (D x (phi G J) * D y (phi G J)) w := by
  have h := (positive G w.length).H_pos J hJ x y w w.length.le_succ
  rw [H_as_L G J x y hJ,val_add,val_sub,D_val] at h
  have hc : C (correlation G J (pair x y)) w = 0 := by cases w <;> simp_all
  rw [hc,zero_sub,neg_add_eq_sub,sub_nonneg] at h
  exact h

theorem inputs (hJ : ∀ e, 0 ≤ J e) :
    Links.Inputs (phi G J) (fun x y => correlation G J (pair x y)) where
  sym := phi_sym G J hJ
  nonneg := phi_nonneg G J hJ
  parity := phi_parity G J
  pair x y := L_single G J x y hJ
  split := split_phi G J hJ

end
end IsingCurrent.CJN
