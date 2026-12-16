import Ising4D.formal.PriceBand

/-!
# Prices for every realization of the earlier holes

The varied incident bonds and all previously erased sites are present
in the original profile. Only the pin comparisons use an earlier
profile. The ordered and intersection estimates retain its density at
the original interpolation parameter.
-/

namespace IsingLattice.Narrow
noncomputable section

open IsingCurrent Price ConnectedHit Simultaneous Gest Depleted Finset
open scoped Classical

structure PriceAt (S : Finset Site) (β γ B I K q ε Z : ℝ)
    (d r s M m N D i j A : ℕ) : Prop where
  scale : MarkScale β γ B I s M m N D
  root : RootBound γ K
  sum : Summable (G γ)
  error : 0 ≤ ε
  positive : 0 ≤ Z
  marks : m ≤ N ∧ N < D
  old : M+1 ≤ r ∧ r+2 ≤ i ∧ 1 ≤ s ∧ d ≤ s ∧ s+2 ≤ i ∧ i ≤ j ∧ j ≤ D
  legs : ∀ a v : S, l1 a.val ≤ 1 → D < spinRadius S v → spinRadius S v ≤ A →
    Charges.adequate γ q v.val → LegAt S γ a v i j m ε
  inverse : ∀ v : S, D < spinRadius S v → spinRadius S v ≤ A →
    Charges.adequate γ q v.val → pairInverse (markRef S γ v m) ≤ Z

variable {S : Finset Site} {a b p : S} {β γ B I K q ε Z u : ℝ}
  {d r s M m N D i j A l L w R : ℕ}

theorem sideEnvelope_nonneg (hγ : 0 ≤ γ) (hs : Summable (G γ)) (V T : Set S)
    (P : Finset Site) (hK : 0 ≤ K) {E f : ℝ} (hE : 0 ≤ E) (hf : 0 ≤ f) (m : ℕ) :
    0 ≤ sideEnvelope S γ K E f m T V P := by
  have hv (Q : Set S) : 0 ≤ visitScore S γ Q P :=
    sum_nonneg fun _ _ => mul_nonneg (G_nonneg hγ _) (Charges.member_bounds _ _).1
  exact mul_nonneg hK (add_nonneg (add_nonneg (mul_nonneg (side_dom hγ hs _ _ _).1 hf)
    (mul_nonneg hE (hv T))) (hv _))

theorem crossEnvelope_nonneg (γ K : ℝ) (V T : Set S)
    (P : Finset Site) {E f : ℝ} (hE : 0 ≤ E) (hf : 0 ≤ f) (hZ : 0 ≤ Z) (N : ℕ) :
    0 ≤ crossEnvelope S γ K Z E f N T V P := by
  have hh (v : S) : 0 ≤ holeTest S v N P := by unfold holeTest; split <;> simp
  exact mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (mul_nonneg (spinSum_nonneg _ _ _)
    (add_nonneg (mul_nonneg hf hZ) hE)) (spinSum_nonneg _ _ _)) (sum_nonneg fun v _ =>
      mul_nonneg (sq_nonneg _) (hh v)))

theorem PriceAt.side (z : PriceAt S β γ B I K q ε Z d r s M m N D i j A)
    (hw : D+N ≤ w) (hp : p.val = 0) (ha : l1 a.val ≤ 1) (b : S)
    (hu : u ∈ Set.Icc (0:ℝ) γ) (R : ℕ) (P : Finset Site) :
    0 ≤ Gest.joint γ p u a b w R P ∧ Gest.joint γ p u a b w R P ≤
      sideEnvelope S γ K (firstBound B I ε s M m N D) (Gest.early γ p u a b d r P)
        m (band S w R) (good S γ q N A w R) P := by
  have hγ := z.scale.lower
  have hs := z.sum
  have hj := strength_nonneg hγ hu.1 p (Gest.kept w R P)
  have hu' := strength_le hγ hu.2 p (Gest.kept w R P)
  have hk := strength_nonneg hγ hu.1 p (Gest.inner r P)
  have hU := middle_subset S w R P
  have hX := older_subset (show r ≤ w by obtain ⟨_,h₁,_,_,_,h₂,h₃⟩ := z.old; omega) R P
  refine ⟨(masked_losses_nonneg hγ hs hj a b _ _ ∅ ∅).1,?_⟩
  by_cases hx : a.val ∈ Gest.inner r P
  · have he := (masked_losses_zero (j:=strength γ p u (Gest.kept w R P)) (a:=a) (b:=b)
      (Or.inl (hX hx)) γ (pullback S (middle w R P)) ∅ ∅).1
    unfold Gest.joint
    rw [he]
    exact sideEnvelope_nonneg hγ hs _ _ _ z.root.pos.le (z.scale.first_nonneg z.error)
      (early_bounds hγ hs hu _ _ _ _ _ _).1 _
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := z.old
  have hr := origin_mask hγ hu hp ha h₁ hx
  refine side_envelope z.scale z.root hs z.error hj hu' hk (mask_rule hγ hs a _)
    (mask_rule hγ hs b _) (mask_rule hγ hs a _) (mask_rule hγ hs b _) ha
    (((maxRadius_le_l1 _).trans ha).trans h₂) h₃ (fun x hx' => hU x hx')
    (fun v h => ((Charges.mem_earlier _ _ _).mp h.1).1) ?_
    (fun A _ => masked_amount hγ hs hu.1 p b hX A)
  intro v hv hv'
  have hd : D < spinRadius S v := (Nat.le_add_right D N).trans_lt
    (hw.trans_lt (hU _ hv).1)
  have hv₁ := z.legs a v ha hd hv'.2.2.2.1 hv'.2.2.2.2
  exact ⟨price_site hγ hu hp hX (kept_subset _ _ _) h₀ hd.le z.marks.2
    (clear_middle hv' P),hv₁.reverse,hv₁.forward.earlier hr h₄ h₅ hv₁.far,
    middle_holes hv' z.marks.1 hv⟩

theorem PriceAt.cross (z : PriceAt S β γ B I K q ε Z d r s M m N D i j A)
    (hw : D+N ≤ w) (hl : D+N ≤ l) (hp : p.val = 0) (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1)
    (hu : u ∈ Set.Icc (0:ℝ) γ) (R L : ℕ) (P : Finset Site) :
    0 ≤ Gest.cross γ p u a b l L w R P ∧ Gest.cross γ p u a b l L w R P ≤
      crossEnvelope S γ K Z (priceError B I ε s M m N D) (Gest.early γ p u a b d r P)
        N (band S l L) (good S γ q N A l L) P := by
  have hγ := z.scale.lower
  have hs := z.sum
  have hj := strength_nonneg hγ hu.1 p (Gest.kept w R P)
  have hu' := strength_le hγ hu.2 p (Gest.kept w R P)
  have hk := strength_nonneg hγ hu.1 p (Gest.inner r P)
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := z.old
  have hX := older_subset (show r ≤ w by omega) R P
  refine ⟨(masked_losses_nonneg hγ hs hj a b _ ∅ _ _).2,?_⟩
  by_cases hx : a.val ∈ Gest.inner r P ∨ b.val ∈ Gest.inner r P
  · have he := (masked_losses_zero (j:=strength γ p u (Gest.kept w R P)) (a:=a) (b:=b)
      (hx.imp (fun h => hX h) (fun h => hX h)) γ ∅ {x | spinRadius S x ≤ l} (band S l L)).2
    exact he.trans_le (crossEnvelope_nonneg γ K _ _ _ (z.scale.price_nonneg z.error)
      (early_bounds hγ hs hu _ _ _ _ _ _).1 z.positive _)
  have hr := origin_mask hγ hu hp ha h₁ (not_or.mp hx).1
  have hr' := origin_mask hγ hu hp hb h₁ (not_or.mp hx).2
  have hD (v : S) (hv : v ∈ good S γ q N A l L) : D < spinRadius S v :=
    (Nat.le_add_right D N).trans_lt (hl.trans_lt (good_band S _ _ _ _ _ _ hv).1)
  refine cross_envelope z.scale z.root hs z.error z.positive hj hu' hk (mask_rule hγ hs a _)
    (mask_rule hγ hs b _) (mask_rule hγ hs a _) (mask_rule hγ hs b _) ha hb
    (((maxRadius_le_l1 _).trans ha).trans h₂) h₃ (fun x h => Nat.le_trans h (by omega)) ?_
    (fun v h => z.inverse _ (hD v h) h.2.2.2.1 h.2.2.2.2)
  intro v _ hv hn
  have hd := hD v hv
  have hv₁ := z.legs a v ha hd hv.2.2.2.1 hv.2.2.2.2
  have hv₂ := z.legs b v hb hd hv.2.2.2.1 hv.2.2.2.2
  refine ⟨price_site hγ hu hp hX (kept_subset _ _ _) h₀ hd.le z.marks.2 (kept_clear hn _ _),
    hv₁.forward.earlier hr h₄ h₅ hv₁.far,hv₂.forward.later hr' h₄ h₅ hv₂.far,
    hv₁.reverse,hv₂.reverse,?_,fun x h => good_window hv x (h.trans z.marks.1)⟩
  intro x hx'
  exact lt_of_not_ge fun h => not_le_of_gt (good_window hv x h).1 hx'

end
end IsingLattice.Narrow
