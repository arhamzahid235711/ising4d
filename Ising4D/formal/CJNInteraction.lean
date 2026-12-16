import Ising4D.formal.CJNQuotient

/-!
# The field derivative of the interaction quotient

Take both orders of a third field derivative. Each computes twice
the contribution from one choice of an outer leg. The average
cancels the two full-graph terms in the derivative of H.
-/

namespace IsingCurrent.CJN
noncomputable section
open CurrentSwitch Finset Jet
open scoped Classical
variable {V E : Type*} (G : Bonds E V) [Fintype E] [Fintype V] [DecidableEq V] (J : E → ℝ)

def leg (x y z : V) : Jet V :=
  ∑ K : Set V, C (clusterMass G J x y K) * R G J K ^ 2 * Loff G J K z

theorem D2_L (x y z : V) (hJ : ∀ e, 0 ≤ J e) :
    D z (D y (L G J x)) = 2 * (D y (L G J x) * L G J z - leg G J x y z) := by
  rw [cjn_ratio G J x y hJ,D_sum,leg,sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun K _ => ?_
  rw [D_scale,D_R_sq G J K z hJ]
  ring

omit [Fintype V] [DecidableEq V] in
theorem two_cancel {f g : Jet V} (h : 2*f = 2*g) : f = g := by
  ext w
  rw [two_mul,two_mul] at h
  have hh := congrArg (fun z : Jet V => z w) h
  change f w + f w = g w + g w at hh
  linarith

theorem D_H (u v w : V) (hJ : ∀ e, 0 ≤ J e) :
    D w (H G J u v) = leg G J u w v + leg G J v w u := by
  have hu : D w (D v (L G J u)) = 2 * (D w (L G J u) * L G J v - leg G J u w v) := by
    rw [(L_sym G J u).comm w v,D2_L G J _ _ _ hJ]
  have hv : D w (D v (L G J u)) = 2 * (D w (L G J v) * L G J u - leg G J v w u) := by
    rw [D_L_symm G J u v hJ,(L_sym G J v).comm w u,D2_L G J _ _ _ hJ]
  apply two_cancel
  rw [H_as_L G J _ _ hJ,D_add,D_sub,D_C,D_mul]
  calc
    _ = 2 * (D w (L G J u) * L G J v + L G J u * D w (L G J v)) -
        D w (D v (L G J u)) - D w (D v (L G J u)) := by ring
    _ = 2 * (D w (L G J u) * L G J v + L G J u * D w (L G J v)) -
        2 * (D w (L G J u) * L G J v - leg G J u w v) -
        2 * (D w (L G J v) * L G J u - leg G J v w u) := by rw [← hu,← hv]
    _ = _ := by ring

end
end IsingCurrent.CJN
