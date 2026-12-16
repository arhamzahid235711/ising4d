import Ising4D.formal.PriceProfile

/-!
# The annular price geometry

The same deterministic marks work at all incident bonds and at every
interpolation parameter. A slab about the first coordinate plane is
removed so a good earlier site has only earlier neighbours in its
observation window. Upper boundaries may be taken outside the volume.
-/

namespace IsingLattice.Narrow
noncomputable section

open IsingCurrent Price ConnectedHit Simultaneous Gest Depleted Finset
open scoped Classical

variable {S : Finset Site} {a b p v : S} {γ u q : ℝ} {r R m N A d : ℕ}
  {P : Finset Site} {X : Set Site}

def band (S : Finset Site) (r R : ℕ) : Set S :=
  {v | r < spinRadius S v ∧ spinRadius S v ≤ R}

def good (S : Finset Site) (γ q : ℝ) (N A r R : ℕ) : Set S :=
  {v | r+N < spinRadius S v ∧ spinRadius S v + N ≤ R ∧ N < (v.val 0).natAbs ∧
    spinRadius S v ≤ A ∧ Charges.adequate γ q v.val}

theorem good_band (S : Finset Site) (γ q : ℝ) (N A r R : ℕ) :
    good S γ q N A r R ⊆ band S r R := by
  intro x h
  exact ⟨(Nat.le_add_right r N).trans_lt h.1,(Nat.le_add_right _ N).trans h.2.1⟩

theorem good_window (hv : v ∈ good S γ q N A r R) (x : S) (hx : radiusAt S v.val x ≤ N) :
    x ∈ band S r R := by
  have h₁ := maxRadius_add_le (v.val-x.val) x.val
  have h₂ := maxRadius_add_le (x.val-v.val) v.val
  rw [sub_add_cancel,maxRadius_symm] at h₁
  rw [sub_add_cancel] at h₂
  have hh := hv.1
  have ht := hv.2.1
  unfold radiusAt at hx
  unfold spinRadius at hh ht
  change r < maxRadius x.val ∧ maxRadius x.val ≤ R
  omega

theorem good_earlier (hv : v ∈ good S γ q N A r R)
    (hy : v.val ∈ Charges.earlier 0 P) (x : S)
    (hx : radiusAt S v.val x ≤ N) (hp : x.val ∈ P) : x.val ∈ Charges.earlier 0 P := by
  have hh := hv.2.2.1
  have hx' := mem_box.mp (maxRadius_le.mp hx) 0
  simp only [Pi.sub_apply] at hx'
  have hlt : v.val 0 < 0 := by
    obtain ⟨_,i,he,hi⟩ := (Charges.mem_earlier _ _ _).mp hy
    by_cases h : i = 0
    · simpa [h] using hi
    have h₀ : v.val 0 = 0 := he 0 (Fin.pos_iff_ne_zero.mpr h)
    omega
  exact (Charges.mem_earlier _ _ _).mpr
    ⟨hp,0,fun i hi => False.elim (not_lt_of_ge (Fin.zero_le _) hi),
      by simp only [Pi.zero_apply]; omega⟩

theorem middle_holes (hv : v ∈ good S γ q N A r R) (hm : m ≤ N)
    (hy : v ∈ pullback S (middle r R P)) :
    localHoles S v m P ⊆ pullback S (middle r R P) := by
  intro x hx
  have hr := (show radiusAt S v.val x ≤ m from hx.2).trans hm
  obtain ⟨h₁,h₂⟩ := good_window hv x hr
  exact ⟨good_earlier hv hy.1 x hr hx.1,
    mem_sdiff.mpr ⟨maxRadius_le.mp h₂,fun h => not_le_of_gt h₁ (maxRadius_le.mpr h)⟩⟩

theorem clear_middle (hv : v ∈ good S γ q N A r R) (P : Finset Site)
    (x : S) (hx : x.val ∈ kept r R P) : N < radiusAt S v.val x := by
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := good_window hv x hn
  exact hx.elim (fun h => not_le_of_gt h₁ (maxRadius_le.mpr h.2))
    (fun h => h.2 (maxRadius_le.mp h₂))

theorem older_subset (hd : d ≤ r) (R : ℕ) (P : Finset Site) :
    Gest.inner d P ⊆ kept r R P :=
  fun _ h => Or.inl ⟨h.1,box_mono hd h.2⟩

theorem kept_subset (r R : ℕ) (P : Finset Site) :
    kept r R P ⊆ Charges.earlier 0 P := fun _ h => h.elim (fun x => x.1) (fun x => x.1)

theorem kept_clear (hn : ¬nearHole S v N P) (r R : ℕ)
    (x : S) (hx : x.val ∈ kept r R P) : N < radiusAt S v.val x :=
  lt_of_not_ge fun hx' => hn ⟨x,((Charges.mem_earlier _ _ _).mp (kept_subset _ _ _ hx)).1,hx'⟩

theorem lost_mask (a : S) (h : a.val ∈ X) (γ : ℝ) :
    mask γ a X = fun _ => 0 := by
  have hh : a ∈ pullback S X := h
  funext y
  simp [mask,terminalWeight,hh]

theorem masked_losses_zero {j : bonds S → ℝ} (h : a.val ∈ X ∨ b.val ∈ X)
    (γ : ℝ) (U L T : Set S) :
    sideLoss (spinGraph S) j a b (mask γ a X) (mask γ b X) U = 0 ∧
      Price.between (spinGraph S) j a b (mask γ a X) (mask γ b X) L T = 0 := by
  rcases h with h|h
  · rw [lost_mask _ h]
    simp [sideLoss,Price.between,armLaw,Triple.source,Ordered.arm]
  rw [lost_mask _ h]
  simp [sideLoss,Price.between,armLaw,Triple.source,Ordered.arm,amount,Ordered.row]

theorem masked_losses_nonneg (hγ : 0 ≤ γ) (hs : Summable (G γ)) {j : bonds S → ℝ}
    (hj : ∀ e, 0 ≤ j e) (a b : S) (X : Set Site) (U L T : Set S) :
    0 ≤ sideLoss (spinGraph S) j a b (mask γ a X) (mask γ b X) U ∧
      0 ≤ Price.between (spinGraph S) j a b (mask γ a X) (mask γ b X) L T := by
  have h₁ := arm_positive (spinGraph S) j _ a hj (mask_rule hγ hs a X).nonneg
  have h₂ := arm_positive (spinGraph S) j _ b hj (mask_rule hγ hs b X).nonneg
  exact ⟨sum_nonneg fun K _ => mul_nonneg (mul_nonneg (h₁ ∅ K)
    (amount_nonneg _ _ _ _ _ hj (mask_rule hγ hs b X).nonneg)) (flag_nonneg _ _),
    sum_nonneg fun K _ => mul_nonneg (h₁ ∅ K)
      (sum_nonneg fun Q _ => mul_nonneg (h₂ _ Q) (flag_nonneg _ _))⟩

end
end IsingLattice.Narrow
