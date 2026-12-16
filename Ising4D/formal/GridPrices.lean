import Ising4D.formal.GridSeparation

/-!
# One scalar bound for every insertion in the grid

The numerical bound separates the tail of the capped marker from
all geometric terms. The growth in T and k is at most linear.
-/

namespace IsingLattice.Grid

noncomputable section

open Real

def bulkPrice (B C c P T : ℝ) (k : ℕ) : ℝ :=
  5 * (128/c * hitExitFactor B C * 2) + T * (2 * neutralFactor B C) +
  4 * markCost * (241*C*P + windowFactor B * (144*C*2) + 2*neutralFactor B C*2) +
  (k:ℝ)*neutralFactor B C*(markCost*2)

variable {B C c H P T η : ℝ} {D M x L i k p : ℕ}

theorem Separation.price_le (u : Separation D M)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 < c) (hT : 0 ≤ T)
    (hH : 0 ≤ H) (hP : H*(M:ℝ)^2 ≤ P)
    (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hx : 0 < x) (hL : D^4*x ≤ L) (hM : D^2*L ≤ M) (hi : i < k) :
    price B C c T H η D x L M i p ≤
      2*T*(1/4:ℝ)^(p+1) + bulkPrice B C c P T k / D := by
  have hd : 0 < D := u.positive
  have step (a b : ℕ) (hab : a ≤ b) : D^a*x ≤ D^b*x :=
    Nat.mul_le_mul_right _ (pow_le_pow_right₀ u.positive hab)
  have hDL : D*L ≤ M :=
    (Nat.mul_le_mul_right _ (le_self_pow₀ u.positive (by decide : 2 ≠ 0))).trans hM
  have hN := hL.trans ((Nat.le_mul_of_pos_left _ hd).trans hDL)
  have hm := (step 2 4 (by decide)).trans hN
  have hF : 1+η ≤ (2:ℝ) := by linarith only [hη']
  have he := u.small_exit (C := C) hB hc hF
    (show 0 < D^3*x by positivity) (show D*(D^3*x) ≤ D^4*x by rw [← mul_assoc,← pow_succ']) hN
  have hr := u.small_return hB hC hF hx (by simpa using step 1 2 (by decide)) hm
  have hh := u.near hC hH hP (show 0 < D^4*x by positivity)
    ((Nat.mul_le_mul_left _ hL).trans hDL)
  have hg := u.gap hB hC (show 0 < D*x by positivity)
    (show D*(D*x) ≤ D^2*x by rw [sq,mul_assoc]) hm
  have hj := u.gap hB hC hx (by simpa using step 1 4 (by decide)) hN
  have hk := u.gap hB hC (lt_of_lt_of_le (by positivity : 0 < D^4*x) hL) hDL le_rfl
  have hw := markCost_pos
  have hn := neutralFactor_nonneg hB hC
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF hT)
    (by positivity : 0 ≤ (1/4:ℝ)^(p+1))
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul hg hF (by positivity) (by positivity)) hT
  have h₃ := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hh hr) (mul_le_mul (mul_le_mul_of_nonneg_left hj
      (by norm_num : (0:ℝ) ≤ 2)) hF (by positivity) (by positivity))) hw.le
  have h₄ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) i)
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) (by positivity))
  have h₆ := mul_le_mul h₅ (mul_le_mul_of_nonneg_left hF hw.le) (by positivity) (by positivity)
  unfold price bandCharge bulkPrice
  simp only [div_eq_mul_inv] at he h₁ h₂ h₃ h₆ ⊢
  linarith only [he,h₁,h₂,h₃,h₆]

/-- Direct construction of the numerical plan. All per-band sum
bounds have been replaced by the single last inequality. -/
def Separation.plan (u : Separation D M) {α ε κ d U : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 < c)
    (hH : 0 ≤ H) (hP : H*(M:ℝ)^2 ≤ P) (hT : 0 < T)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hs : α*T ≤ 1)
    (hp : 36*((p+1:ℕ):ℝ)^2 * markCost ≤ T)
    (hη : gradientCost/c/D ≤ η) (hk : 0 ≤ κ) (h₁ : κ+η ≤ 1)
    (hd : κ+η ≤ d) (he : 0 ≤ ε) (he' : ε ≤ d)
    (hn : (k:ℝ)+1 ≤ U) (hr : exp (-(k:ℝ)*α) ≤ d)
    (hg : neutralFactor B C / D ≤ d)
    (hprice : 2*T*(1/4:ℝ)^(p+1) + bulkPrice B C c P T k / D ≤ ε) :
    Plan B C c H η ε κ d U D M k := by
  have hG := gradientCost_pos
  have h₀ : 0 ≤ η := (by positivity : 0 ≤ gradientCost/c/D).trans hη
  refine ⟨T,α,p,hT,ha,ha',hs,hp,hH,hη,add_nonneg hk h₀,h₁,hd,he,he',hn,hr,?_,?_⟩
  · intro _ _ hx hy hy'
    exact (u.gap hB hC hx hy hy').trans hg
  · intro _ _ _ hx hL hM hi
    exact (u.price_le hB hC hc hT.le hH hP h₀
      (by linarith only [h₁,hk]) hx hL hM hi).trans hprice

end
end IsingLattice.Grid
