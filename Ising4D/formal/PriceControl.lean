import Ising4D.formal.PriceStrip

/-!
# Two averaged inequalities at every incident bond

All parameters and the finite volume are fixed in this statement.
The two annuli may be different. The same earlier density is retained
in each estimate, and no lower bound for it is assumed.
-/

namespace IsingLattice.Narrow
noncomputable section

open IsingCurrent Price Gest Finset
open scoped Classical

variable {S : Finset Site} {β γ B I K q ε Z H C δ θ η : ℝ}
  {d r s M m N D i j A n l w R L : ℕ}

/-- The envelope is valid simultaneously for all larger outer radii
whose actual spin sums obey the indicated common bound. -/
def BandControl (S : Finset Site) (γ H θ η : ℝ) (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (d r N l w : ℕ) : Prop :=
  ∀ R L : ℕ, w+N ≤ R → l+N ≤ L → spinSum S γ (band S w R) ≤ H →
    spinSum S γ (band S l L) ≤ H → ∀ p : S, p.val = 0 →
    ∀ a b : S, l1 a.val ≤ 1 → l1 b.val ≤ 1 → ∀ u ∈ Set.Icc (0:ℝ) γ,
      let W := Cylinder.palmWeights hγ hs 0
      let E := θ * W.avg (Gest.early γ p u a b d r) + η
      W.avg (Gest.joint γ p u a b w R) ≤ E ∧ W.avg (Gest.cross γ p u a b l L w R) ≤ E

theorem discard_bound (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hIR : InfraredMajorant γ I)
    (hq : 0 ≤ q) (hd : 0 < D) (hn : N ≤ D) (hw : D ≤ w) (hu : w+N ≤ R)
    (ha : 0 < A) (hi : A ≤ 2^n) (S : Finset Site) :
    spinSum S γ (band S w R \ good S γ q N A w R) ≤ discardBudget γ I q N D A n := by
  apply (band_discard hγ hs hIR hq (hd.trans_le hw) (hn.trans hw) hu ha hi S).trans
  unfold discardBudget stripBudget
  apply add_le_add _ le_rfl
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  gcongr

def PriceAt.score (S : Finset Site) (γ q Z : ℝ)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (D A m : ℕ) : Prop :=
  ∀ v : S, D < spinRadius S v → spinRadius S v ≤ A → Charges.adequate γ q v.val →
    (Cylinder.palmWeights hγ hs 0).avg (Narrow.score S γ v m) ≤ G γ v.val * Z

theorem PriceAt.control (z : PriceAt S β γ B I K q ε Z d r s M m N D i j A)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hI : 0 ≤ I) (hIR : InfraredMajorant γ I)
    (hw : D+N ≤ w) (hl : D+N ≤ l) (hq : 0 ≤ q) (ha : 0 < A) (hi : A ≤ 2^n)
    (hC : 0 < C)
    (hm : (Cylinder.palmWeights hγ hs 0).Split (fun P => box r ∩ P) (fun P => P \ box D) δ)
    (hv : PriceAt.score S γ q Z hγ hs D A m)
    (hθ : K^2*(H*Z) ≤ θ)
    (hη : sideBudget γ K (firstBound B I ε s M m N D) C δ H
      (discardBudget γ I q N D A n) ≤ η)
    (hη' : crossBudget K (priceError B I ε s M m N D) I H
      (discardBudget γ I q N D A n) N D ≤ η) :
    BandControl S γ H θ η hγ hs d r N l w := by
  intro R L hR hL hW hT p hp a b hat hbt u hu
  let W := Cylinder.palmWeights hγ hs 0
  let f := Gest.early γ p u a b d r
  have hf := early_bounds hγ hs hu p a b d r
  have hn : 0 ≤ W.avg f := tsum_nonneg fun P => mul_nonneg (W.nonneg P) (hf P).1
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) z.marks.2
  have hE := z.scale.first_nonneg z.error
  have hG := z.scale.price_nonneg z.error
  have h₁ := discard_bound hγ hs hIR hq hD z.marks.2.le
    (show D ≤ w by omega) hR ha hi S
  have h₂ := discard_bound hγ hs hIR hq hD z.marks.2.le
    (show D ≤ l by omega) hL ha hi S
  have h₃ (v : S) (h : v ∈ good S γ q N A w R) : D+m < maxRadius v.val :=
    (Nat.add_le_add (show D ≤ w by omega) z.marks.1).trans_lt h.1
  have h₄ : K*(H*Z) ≤ θ := by
    apply le_trans _ hθ
    exact mul_le_mul_of_nonneg_right (by simpa [sq] using mul_le_mul_of_nonneg_left z.root.one z.root.pos.le)
      (mul_nonneg ((spinSum_nonneg _ _ _).trans hW) z.positive)
  constructor
  · have he := avg_side hγ hs z.root.pos.le hE z.positive hC hW
      (good_band S γ q N A w R) h₁ h₃ hm hf (early_visible γ p u a b d r)
      (fun v h => hv v ((Nat.le_add_right D m).trans_lt (h₃ v h)) h.2.2.2.1 h.2.2.2.2)
      (z.side hw hp hat b hu R)
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right h₄ hn) hη)
  · have he := avg_cross hγ hs hI hIR hG z.positive hT h₂
      (fun _ h => hl.trans (show l < _ from h.1).le) hf (z.cross hw hl hp hat hbt hu R L)
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hθ hn) hη')

end
end IsingLattice.Narrow
