import Ising4D.formal.GridDraw

/-!
# Uniform comparison at bounded logarithmic scales

A fixed endpoint can lie arbitrarily far away. Griffiths bounds the
shifted row by the reciprocal two-point function at the displacement,
so the required constant depends only on the bound for the displacement.
-/

namespace IsingLattice.Grid

noncomputable section

open IsingCurrent Real Filter Cylinder.Modified
open scoped Classical

variable {γ Z c₀ C₀ : ℝ} {o a : Site} {m n M R : ℕ} {h : Site → ℝ}

def localMass (C₀ : ℝ) (R : ℕ) : ℝ :=
  max (exp C₀) (initialAxis (4*R))⁻¹

theorem localMass_pos (C₀ : ℝ) (R : ℕ) : 0 < localMass C₀ R :=
  (exp_pos _).trans_le (le_max_left _ _)

theorem point_ratio_le (hγ : betaC/2 ≤ γ) (ha : maxRadius (a-o) ≤ R) (y : Site) :
    G γ (y-a) / G γ (y-o) ≤ (initialAxis (4*R))⁻¹ := by
  have hβ := (half_pos critical_point_bounds.1).trans_le hγ
  have hM := mms_lower hβ.le
  have h₁ := l1_le_of_mem_box (maxRadius_le.mp ha)
  have h₂ := (initialAxis_le (n₀ := 4*R) hγ hM (4*R) (le_max_right _ _)).trans
    (hM _ _ h₁).2
  have h₃ := G_chain hβ.le (a-o) (y-o)
  rw [sub_sub_sub_cancel_right] at h₃
  have h₄ := (mul_le_mul_of_nonneg_right h₂ (G_nonneg hβ.le (y-a))).trans h₃
  have hy := (G_axis_pos hβ (l1 (y-o))).trans_le (hM _ _ le_rfl).2
  rw [← one_div, div_le_div_iff₀ hy (initialAxis_pos _),one_mul,mul_comm]
  exact h₄

theorem Admissible.row_bound (t : Admissible γ o M c₀ C₀ h)
    (hγ : betaC/2 ≤ γ) (hs : Summable (G γ)) (hC : 0 ≤ C₀)
    (hM : 1 ≤ M) (ha : maxRadius (a-o) ≤ M) (hR : M ≤ R) :
    (∑' y, G γ (y-a) * h y) ≤ localMass C₀ R := by
  have hβ := (half_pos critical_point_bounds.1).le.trans hγ
  rcases t with rfl | ⟨y,_,_,rfl⟩ | ⟨l,hl,hm,rfl⟩
  · rw [tsum_mul_right,G_row_tsum,mul_inv_cancel₀ (chi_pos hβ hs).ne']
    exact (one_le_exp_iff.mpr hC).trans (le_max_left _ _)
  · rw [(fixedWeight_row γ o y a).tsum_eq]
    exact (point_ratio_le hγ (ha.trans hR) _).trans (le_max_right _ _)
  · rw [(tiltWeight_row hβ l hl o a).tsum_eq]
    refine le_trans (exp_le_exp.mpr ?_) (le_max_left _ _)
    apply (le_abs_self _).trans
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hM : (0:ℝ) < M)
    exact (hm _).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hC)

theorem Admissible.reduce (t : Admissible γ o M c₀ C₀ h) (hr : R ≤ M) :
    Admissible γ o R c₀ C₀ h := by
  rcases t with hs | ⟨y,hy,hp,hh⟩ | ⟨l,hl,hm,hh⟩
  · exact Or.inl hs
  · exact Or.inr (Or.inl ⟨y,hr.trans hy,hp,hh⟩)
  · exact Or.inr (Or.inr ⟨l,hl,fun z =>
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (abs_nonneg _)).trans (hm z),hh⟩)

/-- No logarithmic gap is used here. The row argument even allows
the two test supports to overlap at the smallest scales. -/
theorem Admissible.small (t : Admissible γ o M c₀ C₀ h)
    (hγ : betaC/2 ≤ γ) (hs : Summable (G γ)) (hC : 0 ≤ C₀)
    (hm : m ≤ M) (hn : n ≤ M) (hM : 1 ≤ M) (hR : M ≤ R) (N : ℕ) :
    Comparison γ o h m n N (2*localMass C₀ R) := by
  have hβ := (half_pos critical_point_bounds.1).le.trans hγ
  refine Eventually.of_forall ?_
  intro S J L D X Y s a b ha hb Z Ψ _ hZ hz
  have hu (z : S) (hz : radiusAt S o z ≤ M) (j : bonds S → ℝ) (P : Set S)
      (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
      (f : S → Counts (bonds S) → ℝ) (hf : ∀ y k, |f y k| ≤ Z) :
      |terminalObserve (spinGraph S) j P z (fun y => h y.val) f| ≤ localMass C₀ R * Z := by
    have hw := t.row hβ hs z.val
    exact (terminalObserve_abs _ _ _ _ _ _ hj (fun _ => hw.nonneg _) hf).trans
      (mul_le_mul_of_nonneg_right ((ambient_row_le hβ S j hj hub P z h hw.nonneg
        hw.summable.hasSum).trans (t.row_bound hγ hs hC hM hz hR)) hZ)
  have hJ (e) := (s.arms.nonneg e).trans (s.arms.inner e)
  have hL (e) := (s.arms.nonneg e).trans (s.arms.outer e)
  have hD (e) := (s.arms.inner e).trans (s.arms.bound_inner e)
  have h₁ := hu a (ha.trans hm) D (X ∪ Y) s.arms.nonneg hD
    (fun y k => Ψ y k k) (fun _ _ => hz _ _ _)
  have h₂ (k : Counts (bonds S)) := hu b (hb.trans hn) L Y hL s.arms.bound_outer
    (fun y r => Ψ y k r) (fun _ _ => hz _ _ _)
  have h₃ := (terminalObserve_abs (spinGraph S) J X a (fun _ => (chi γ)⁻¹)
    _ hJ (fun _ => inv_nonneg.mpr (chi_pos hβ hs).le) (fun _ k => h₂ k)).trans
      (mul_le_of_le_one_left (mul_nonneg (localMass_pos _ _).le hZ)
        (chi_row_le hβ hs S J hJ s.arms.bound_inner X a))
  exact (abs_sub _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))

end
end IsingLattice.Grid
