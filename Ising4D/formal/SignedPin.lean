import Ising4D.formal.PinPath

/-!
# Returning a weighted detector to a pinned terminal

The product estimate is used with its sign reversed. The discrepancy
of the *full*, finite-volume pinned row from one is paid explicitly.
No reciprocal of a depleted correlation appears. The inner row may
already have an arbitrary mask.
-/

namespace IsingLattice.Charges
noncomputable section

open IsingCurrent Price ConnectedHit Detector Grid Filter
open scoped Classical

variable {S : Finset Site} {β ε : ℝ} {d m M : ℕ} {o y : Site}
  {a b x z : S} {T : Set S} {j : bonds S → ℝ}

def pinDebt (β : ℝ) (z x : S) : ℝ :=
  1 - amount (spinGraph S) (fun _ => β) (atPin β z x) z ∅

theorem pinDebt_nonneg (hβ : 0 ≤ β) (z x : S) : 0 ≤ pinDebt β z x :=
  sub_nonneg.mpr (pin_amount_one hβ (fun _ => hβ) (fun _ => le_rfl) z x _ le_rfl)

def SignedPin (S : Finset Site) (β : ℝ) (o y : Site) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ z x : S, z.val = o → x.val = y → ∀ (a : S) (j : bonds S → ℝ) (T : Set S),
    (∀ e, 0 ≤ j e) → (∀ e, j e ≤ β) → (∀ e, ¬insideCut S o m e → j e = β) →
    T ⊆ hitRegion S o m → radiusAt S o a ≤ m → x ∉ T →
    Held (spinGraph S) j j a (terminalWeight (palmWeight S β) T a)
      (terminalWeight (atPin β z x) T a) (insideCut S o m) (ε + pinDebt β z x)

theorem signedPin_of_comparison (hβ : 0 ≤ β) (hs : Summable (G β)) (he : 0 ≤ ε)
    (g : Comparison β o (fixedWeight β o y) m m M ε) :
    ∀ᶠ S : Finset Site in atTop, SignedPin S β o y m ε := by
  filter_upwards [g] with S hS z x hz hx a j T hj hub hfree hT ha hxt
  subst o y
  intro t ht F ho hf
  by_cases hat : a ∈ T
  · have hzero (h : S → ℝ) : terminalWeight h T a = 0 := by
      funext v
      simp [terminalWeight,hat]
    rw [hzero,hzero]
    exact le_add_of_nonneg_right (mul_nonneg ht (add_nonneg he (pinDebt_nonneg hβ z x)))
  have h : TwoEnds S z.val m M β j (fun _ => β) j T ∅ :=
    ⟨⟨hj,le_rfl,hub,hub,le_rfl,fun _ _ => rfl,fun e he' => hfree e (not_le.mpr he'),
      hT,Set.empty_subset _⟩,hfree,fun _ _ => rfl⟩
  have hp := hS _ _ _ _ _ h a z ha (by simp [radiusAt]) t (fun _ r _ => F r)
    (fun _ n _ n' _ hn _ => ho n n' hn) ht
    (fun _ n _ => (abs_of_nonneg (hf n).1).trans_le (hf n).2)
  rw [Set.union_empty] at hp
  have hw := weight_nonneg_palm (S := S) hβ hs
  have hm := (test_bounds (spinGraph S) j a _ hj (terminalWeight_nonneg hw T a) hf).2.trans
    (mul_le_of_le_one_left ht (weight_cap_palm hβ hs j hj hub a _ (mask_le hw T a)))
  have hd := mul_le_mul_of_nonneg_left hm (pinDebt_nonneg hβ z x)
  have hw' : (fun _ : S => (chi β)⁻¹) = palmWeight S β := by
    funext v
    simp [palmWeight,one_div]
  have hx' : (fun v : S => fixedWeight β z.val x.val v.val) = atPin β z x := by
    funext v
    by_cases hv : v = x
    · subst v
      simp [fixedWeight,atPin,pin]
    have hy : v.val ≠ x.val := fun h => hv (Subtype.ext h)
    simp [fixedWeight,atPin,pin,hv,hy]
  have hzero (h : S → ℝ) : terminalWeight h ∅ z = h := by funext v; simp [terminalWeight]
  simp only [hx',hw',← test_terminal,hzero,test_const,test_scale] at hp
  unfold pinDebt at hd ⊢
  linarith only [neg_le_abs _ |>.trans hp, hd]

theorem SignedPin.local (g : SignedPin S β z.val x.val m ε)
    (hβ : 0 ≤ β) (hs : Summable (G β))
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hfree : ∀ e, ¬insideCut S z.val m e → j e = β)
    (hT : T ⊆ hitRegion S z.val m) (ha : radiusAt S z.val a ≤ m)
    (hxt : x ∉ T) (hd : d ≤ m) (b : S) :
    Price.localJ (spinGraph S) j a b (terminalWeight (palmWeight S β) T a)
      (terminalWeight (palmWeight S β) T b) (radiusAt S z.val) d ≤
    Price.localJ (spinGraph S) j a b (terminalWeight (atPin β z x) T a)
      (terminalWeight (palmWeight S β) T b) (radiusAt S z.val) d + (ε + pinDebt β z x) := by
  have hs' := g z x rfl rfl a j T hj hub hfree hT ha hxt zero_le_one
  have hw := weight_nonneg_palm (S := S) hβ hs
  have hu := weight_cap_palm hβ hs j hj hub b _ (mask_le hw T b)
  rw [localJ_test _ _ _ _ _ _ _ _ hj,localJ_test _ _ _ _ _ _ _ _ hj]
  have hi (e : bonds S) (h : ¬above (spinGraph S) (radiusAt S z.val) d e) :
      insideCut S z.val m e := (le_of_not_gt (not_or.mp h).1).trans hd
  have h0 (n) := test_unit (spinGraph S) j b _ hj (terminalWeight_nonneg hw T b)
    hu (localTest_unit (spinGraph S) a b (radiusAt S z.val) d n)
  refine (hs' _ ?_ h0).trans_eq (by rw [one_mul])
  intro n n' hn
  exact congrArg (test (spinGraph S) j b _) (funext fun w => by
    rw [localTest_flip _ a b,localTest_flip _ a b]
    exact localTest_observes _ _ _ _ _ hi w n n' hn)

end
end IsingLattice.Charges
