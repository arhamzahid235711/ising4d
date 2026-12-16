import Ising4D.formal.PriceAverage
import Ising4D.formal.GestPricesAt
import Ising4D.formal.Monotonicity

/-!
# Nested deletions and the incident-bond profile

Both source masks include the root. An earlier root already deleted
therefore gives zero on every more depleted graph. The comparison of
the continuation row uses the same earlier stopped component on the
two graphs, without replacing its distribution.
-/

namespace IsingLattice.Narrow
noncomputable section

open IsingCurrent Price ConnectedHit Simultaneous Gest Depleted Finset
open scoped Classical

variable {S : Finset Site} {a b p v : S} {γ u : ℝ} {r s M N D : ℕ}
  {P : Finset Site} {X Y : Set Site}

theorem strength_order (hγ : 0 ≤ γ) (hu : 0 ≤ u) (p : S) (h : X ⊆ Y) :
    strength γ p u Y ≤ strength γ p u X := by
  intro e
  by_cases hh : incident (spinGraph S) (pullback S Y) e
  · have ht := strength_nonneg hγ hu p X e
    simpa only [strength,eraseSites,eraseBonds,replaceOn,if_pos hh,Pi.zero_apply] using ht
  have hn : ¬incident (spinGraph S) (pullback S X) e :=
    fun he => hh (he.imp (fun hz => h hz) (fun hz => h hz))
  simp [strength,eraseSites,eraseBonds,replaceOn,hh,hn]

theorem mask_order (hγ : 0 ≤ γ) (hs : Summable (G γ)) (a : S) (h : X ⊆ Y) :
    mask γ a Y ≤ mask γ a X := by
  intro x
  by_cases hh : a ∈ pullback S Y ∨ x ∈ pullback S Y
  · have ht := (mask_rule hγ hs a X).nonneg x
    simpa only [mask,terminalWeight,if_pos hh] using ht
  have hn : ¬(a ∈ pullback S X ∨ x ∈ pullback S X) :=
    fun he => hh (he.imp (fun hz => h hz) (fun hz => h hz))
  simp [mask,terminalWeight,hh,hn]

theorem masked_amount (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hu : 0 ≤ u)
    (p b : S) (h : X ⊆ Y) (A : Set S) :
    amount (spinGraph S) (strength γ p u Y) (mask γ b Y) b A ≤
      amount (spinGraph S) (strength γ p u X) (mask γ b X) b A :=
  sum_le_sum fun x _ => mul_le_mul (mask_order hγ hs b h x)
    (remaining_mono _ _ _ _ _ _ (strength_nonneg hγ hu p Y) (strength_order hγ hu p h))
    (remaining_nonneg _ _ _ _ _ (strength_nonneg hγ hu p Y)) ((mask_rule hγ hs b X).nonneg x)

theorem early_bounds (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hu : u ∈ Set.Icc (0:ℝ) γ)
    (p a b : S) (d r : ℕ) (P : Finset Site) :
    0 ≤ early γ p u a b d r P ∧ early γ p u a b d r P ≤ 1 := by
  have hk := strength_nonneg hγ hu.1 p (Gest.inner r P)
  have ht := strength_le hγ hu.2 p (Gest.inner r P)
  have hh := mask_rule hγ hs a (Gest.inner r P)
  have hw := mask_rule hγ hs b (Gest.inner r P)
  refine ⟨Price.localJ_nonneg _ _ _ _ _ _ _ _ hk hh.nonneg hw.nonneg,
    (Price.localJ_le _ _ _ _ _ _ _ _ hk hh.nonneg hw.nonneg).trans ?_⟩
  exact (mul_le_of_le_one_right (amount_nonneg _ _ _ _ _ hk hh.nonneg)
    (weight_cap_palm hγ hs _ hk ht _ _ hw.le)).trans (weight_cap_palm hγ hs _ hk ht _ _ hh.le)

theorem early_visible (γ : ℝ) (p : S) (u : ℝ) (a b : S) (d r : ℕ) (P : Finset Site) :
    early γ p u a b d r (box r ∩ P) = early γ p u a b d r P := by
  have he : Gest.inner r (box r ∩ P) = Gest.inner r P := by
    ext x
    simp only [Gest.inner,Set.mem_inter_iff,Charges.mem_earlier,mem_inter,mem_coe]
    tauto
  unfold early
  rw [he]

theorem origin_mask (hγ : 0 ≤ γ) (hu : u ∈ Set.Icc (0:ℝ) γ)
    (hp : p.val = 0) (ha : l1 a.val ≤ 1) (hr : r+2 ≤ s) (hx : a.val ∉ Gest.inner r P) :
    RootMask S γ a (strength γ p u (Gest.inner r P)) (pullback S (Gest.inner r P)) s := by
  have hn : spinRadius S a ≤ 1 := (maxRadius_le_l1 _).trans ha
  have ht (x : S) (h : x ∈ pullback S (Gest.inner r P) ∨ x ∈ ({p} : Set S)) :
      radiusAt S a.val x + 1 ≤ s := by
    have hr' : spinRadius S x ≤ r := by
      rcases h with h|h
      · exact maxRadius_le.mpr h.2
      rw [Set.mem_singleton_iff] at h
      simp [spinRadius,h,hp]
    have hn' := near_center hn x
    omega
  refine ⟨hn,strength_nonneg hγ hu.1 p _,strength_le hγ hu.2 p _,?_,?_,hx⟩
  · intro e he
    have hL (x : S) (_hh : radiusAt S a.val x ≤ radiusAt S a.val ((spinGraph S).left e) + 1)
        (hh' : radiusAt S a.val ((spinGraph S).left e) ≤ radiusAt S a.val x + 1) :
        ¬(x ∈ pullback S (Gest.inner r P) ∨ x ∈ ({p} : Set S)) :=
      fun hx => he (hh'.trans (ht x hx))
    have h₁ := hL ((spinGraph S).left e) (Nat.le_succ _) (Nat.le_succ _)
    have h₂ := hL ((spinGraph S).right e) (radiusAt_height S a.val e).2 (radiusAt_height S a.val e).1
    have hi : ¬incident (spinGraph S) (pullback S (Gest.inner r P)) e :=
      fun h => h.elim (fun x => h₁ (Or.inl x)) (fun x => h₂ (Or.inl x))
    have hj : ¬incident (spinGraph S) {p} e :=
      fun h => h.elim (fun x => h₁ (Or.inr x)) (fun x => h₂ (Or.inr x))
    simp [strength,eraseSites,eraseBonds,replaceOn,hi,incidentPath,hj]
  · exact fun x h => (Nat.le_succ _).trans (ht x (Or.inl h))

theorem price_site (hγ : 0 ≤ γ) (hu : u ∈ Set.Icc (0:ℝ) γ) (hp : p.val = 0)
    (hX : Gest.inner r P ⊆ X) (hP : X ⊆ Charges.earlier 0 P) (hr : M+1 ≤ r)
    (hv : D ≤ spinRadius S v) (hn : N < D)
    (hfree : ∀ x : S, x.val ∈ X → N < radiusAt S v.val x) :
    MarkSite S γ M N D (strength γ p u X) (strength γ p u (Gest.inner r P)) v := by
  refine ⟨strength_nonneg hγ hu.1 p X,strength_order hγ hu.1 p hX,
    strength_le hγ hu.2 p _,?_,?_,hv⟩
  · intro e he
    have hf (x : S) (h : spinRadius S x ≤ M+1) :
        x ∈ pullback S X ↔ x ∈ pullback S (Gest.inner r P) :=
      ⟨fun hz => ⟨hP hz,maxRadius_le.mp (h.trans hr)⟩,fun hz => hX hz⟩
    have hi : incident (spinGraph S) (pullback S X) e ↔
        incident (spinGraph S) (pullback S (Gest.inner r P)) e := or_congr
      (hf _ (he.trans (Nat.le_succ _))) (hf _ ((spinRadius_height S e).2.trans
        (Nat.succ_le_succ he)))
    simp only [strength,eraseSites,eraseBonds,replaceOn,hi]
  · intro e he
    have hl := he.le
    have hx := (radiusAt_height S v.val e).2.trans he
    have hr' : N < radiusAt S v.val p := by
      simp only [radiusAt,hp,zero_sub,maxRadius_neg]
      exact hn.trans_le hv
    have hi : ¬incident (spinGraph S) (pullback S X) e :=
      fun h => h.elim (fun h' => not_le_of_gt (hfree _ h') hl) (fun h' => not_le_of_gt (hfree _ h') hx)
    have hp' (x : S) (h : radiusAt S v.val x ≤ N) : x ∉ ({p} : Set S) :=
      fun h' => not_le_of_gt hr' ((Set.mem_singleton_iff.mp h') ▸ h)
    have hj : ¬incident (spinGraph S) {p} e := not_or.mpr ⟨hp' _ hl,hp' _ hx⟩
    simp [strength,eraseSites,eraseBonds,replaceOn,hi,incidentPath,hj]

end
end IsingLattice.Narrow
