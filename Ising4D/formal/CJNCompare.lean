import Ising4D.formal.CJNBond
import Ising4D.formal.JetOrder

/-!
# From the sign of H to monotonicity of logarithmic derivatives

At order n, multiplying the one-bond difference by 1−sH gives
s DₓH. Because H has zero constant term, inverting this factor
only uses its first n orders. We then change the remaining bonds
one at a time.
-/

namespace IsingCurrent.CJN
noncomputable section
open CurrentSwitch Finset Jet
open scoped Classical

variable {V E : Type*} (G : Bonds E V) [Fintype E] [DecidableEq V]
  (J K : E → ℝ)

theorem cancel_L (x : V) (hJ : ∀ e, 0 ≤ J e) :
    F G J * L G J x = -D x (F G J) := by
  rw [L,mul_left_comm,mul_inv1 (F_nil G J hJ),mul_one]

theorem L_step (x : V) {u : Jet V} (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (he : F G K = F G J * (1-u)) :
    (1-u) * (L G K x - L G J x) = D x u := by
  apply cancel (F_nil G J hJ)
  calc
    _ = F G K * L G K x - F G J * L G J x * (1-u) := by rw [he]; ring
    _ = _ := by rw [cancel_L G K x hK,cancel_L G J x hJ,he,D_mul,D_sub,D_one]; ring

variable [Fintype V] {n : ℕ}

theorem L_increase (x : V) (e : E) (hJ : ∀ i, 0 ≤ J i) (h : J ≤ K)
    (hc : ∀ i, i ≠ e → J i = K i)
    (hp : PosTo (n+1) (H G J (G.left e) (G.right e))) :
    PosTo n (L G K x - L G J x) := by
  have hs := hp.scale (slope_nonneg G J K e (h e))
  have h₀ : (C (slope G J K e) * H G J (G.left e) (G.right e) : Jet V) [] = 0 := by
    rw [C_mul,H_nil,mul_zero]
  exact (hs.restrict n.le_succ).quotient (hs.deriv x) h₀
    (L_step G J K x hJ (fun i => (hJ i).trans (h i)) (F_step G J K e hc hJ))

theorem L_mono_of_H (x : V) (hJ : ∀ i, 0 ≤ J i) (h : J ≤ K)
    (hp : ∀ M : E → ℝ, (∀ i, 0 ≤ M i) → ∀ u v, PosTo (n+1) (H G M u v)) :
    PosTo n (L G K x - L G J x) := by
  let change := fun (S : Finset E) (i : E) => if i ∈ S then K i else J i
  have hm (S : Finset E) (i : E) : 0 ≤ change S i := by
    unfold change
    split
    · exact (hJ i).trans (h i)
    · exact hJ i
  have ht (S : Finset E) : PosTo n (L G (change S) x - L G J x) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show change ∅ = J by funext i; simp [change],sub_self]
      exact posTo_zero
    | @insert e S he ih =>
      have hk : change S ≤ change (insert e S) := by
        intro i
        by_cases hi : i = e
        · subst i
          simpa [change,he] using h e
        · simp [change,hi]
      have hc (i : E) (hi : i ≠ e) : change S i = change (insert e S) i := by
        simp [change,hi]
      have ht := L_increase G _ _ x e (hm S) hk hc (hp _ (hm S) _ _)
      simpa only [sub_add_sub_cancel] using ht.add ih
  simpa only [show change univ = K by funext i; simp [change]] using ht univ

end
end IsingCurrent.CJN
