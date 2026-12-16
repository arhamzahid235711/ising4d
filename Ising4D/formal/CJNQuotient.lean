import Ising4D.formal.CJNImag

/-!
# Logarithmic derivatives of finite Ising jets

L is the first derivative of minus log F. The ratio R compares a
complement with the full graph. H is the change under an infinitesimal
change of one interaction. The identities here are purely algebraic.
-/

namespace IsingCurrent.CJN
noncomputable section
open CurrentSwitch Finset Jet
open scoped Classical
variable {V E : Type*} (G : Bonds E V) [Fintype E] [DecidableEq V] (J : E → ℝ)

def L (x : V) : Jet V := -D x (F G J) * inv1 (F G J)
def R (K : Set V) : Jet V := outsideF G J K * inv1 (F G J)
def Loff (K : Set V) (x : V) : Jet V :=
  -D x (outsideF G J K) * inv1 (outsideF G J K)
def H (x y : V) : Jet V := C (correlation G J (pair x y)) - B G J x y * inv1 (F G J)

theorem L_sym (x : V) : Sym (L G J x) :=
  ((F_sym G J).deriv x).neg.mul (F_sym G J).inv

theorem Loff_in (K : Set V) {x : V} (hx : x ∈ K) : Loff G J K x = 0 := by
  rw [Loff,outsideF,D_keep_in K hx,neg_zero,zero_mul]

theorem Loff_out (K : Set V) {x : V} (hx : x ∉ K) (hJ : ∀ e, 0 ≤ J e) :
    Loff G J K x = keep K (L G (eraseSites G K J) x) := by
  have hf := F_nil G _ (eraseSites_nonneg G K J hJ)
  rw [Loff,outsideF,D_keep_out K hx,L,keep_mul,keep_neg,keep_inv K hf]

theorem R_nil (K : Set V) (hJ : ∀ e, 0 ≤ J e) : R G J K [] = 1 := by
  rw [R,mul_nil,outsideF_nil G J K hJ,inv1_nil,one_mul]

theorem H_nil (x y : V) : H G J x y [] = 0 := by
  rw [H,val_sub,mul_nil,C_nil,B_nil,inv1_nil,mul_one,sub_self]

theorem D_L (x y : V) (hJ : ∀ e, 0 ≤ J e) :
    D y (L G J x) = B G J x y * inv1 (F G J) + L G J x * L G J y := by
  unfold L
  rw [D_div (F_nil G J hJ),D_neg,B]
  ring

theorem D_L_symm (x y : V) (hJ : ∀ e, 0 ≤ J e) :
    D y (L G J x) = D x (L G J y) := by
  rw [D_L G J _ _ hJ,D_L G J _ _ hJ,B_symm G J x y,mul_comm (L G J x)]

theorem H_as_L (x y : V) (hJ : ∀ e, 0 ≤ J e) :
    H G J x y = C (correlation G J (pair x y)) - D y (L G J x) + L G J x * L G J y := by
  rw [H,D_L G J x y hJ]
  ring

theorem D_R (K : Set V) (x : V) (hJ : ∀ e, 0 ≤ J e) :
    D x (R G J K) = R G J K * (L G J x - Loff G J K x) := by
  rw [R,D_div (F_nil G J hJ),L,Loff]
  have hm := mul_inv1 (outsideF_nil G J K hJ)
  calc
    _ = (outsideF G J K * inv1 (outsideF G J K)) * D x (outsideF G J K) *
        inv1 (F G J) - outsideF G J K * inv1 (F G J) * (D x (F G J) * inv1 (F G J)) :=
      by rw [hm,one_mul]
    _ = _ := by ring

theorem D_R_sq (K : Set V) (x : V) (hJ : ∀ e, 0 ≤ J e) :
    D x (R G J K ^ 2) = 2 * (R G J K ^ 2) * (L G J x - Loff G J K x) := by
  rw [pow_two,D_mul,D_R G J K x hJ]
  ring

variable [Fintype V]

theorem L_nil (x : V) : L G J x [] = 0 := by
  have hp : F G J [x] = 0 := F_parity G J [x] (by simp)
  rw [L,mul_nil,val_neg,D_val,hp,neg_zero,zero_mul]

theorem L_single (x y : V) (hJ : ∀ e, 0 ≤ J e) :
    L G J x [y] = correlation G J (pair x y) := by
  rw [← D_val,D_L G J x y hJ,val_add,mul_nil,mul_nil,B_nil,inv1_nil,mul_one,L_nil,
    zero_mul,add_zero]

theorem cjn_ratio (x y : V) (hJ : ∀ e, 0 ≤ J e) :
    D y (L G J x) = ∑ K : Set V, C (clusterMass G J x y K) * R G J K ^ 2 := by
  rw [D_L G J x y hJ]
  calc
    _ = (B G J x y * F G J + D x (F G J) * D y (F G J)) * inv1 (F G J) ^ 2 := by
      have hf := mul_inv1 (F_nil G J hJ)
      rw [add_mul,show B G J x y * F G J * inv1 (F G J) ^ 2 =
          B G J x y * inv1 (F G J) from by
        rw [pow_two,← mul_assoc,mul_assoc (B G J x y) (F G J),hf,mul_one]]
      unfold L
      ring
    _ = _ := by
      rw [signed_cjn G J x y hJ,sum_mul]
      refine sum_congr rfl fun K _ => ?_
      unfold R
      ring

end
end IsingCurrent.CJN
