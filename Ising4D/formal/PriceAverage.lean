import Ising4D.formal.PriceLoss

/-!
# Error ledger at the level of unnormalised prices

Here A bounds the spin sum in the entire band, d pays for the discarded
deterministic marks and C caps the reciprocal-weighted visit test.
Mixing error δ multiplies C. The earlier mass is multiplied by A times
the inverse moment bound Z.
-/

namespace IsingLattice.Narrow
noncomputable section

open IsingCurrent Price Charges Finset Filter
open scoped Classical

variable {γ I K Z E C δ A d : ℝ} {S : Finset Site} {D N l m r : ℕ}
  {T V : Set S} {F f : Finset Site → ℝ}

private theorem avg_upper {α : Type*} (W : PalmWeights α) {X Y U : α → ℝ} {p q r : ℝ}
    (hp : ∀ x, |X x| ≤ p) (hq : ∀ x, |Y x| ≤ q) (hr : ∀ x, |U x| ≤ r)
    (K : ℝ) {F : α → ℝ} (h : ∀ x, 0 ≤ F x ∧ F x ≤ K*(X x+Y x+U x)) :
    W.avg F ≤ K*(W.avg X + W.avg Y + W.avg U) := by
  have hxy (x) := (abs_add_le (X x) (Y x)).trans (add_le_add (hp x) (hq x))
  have hb (x) : |K * (X x + Y x + U x)| ≤ |K| * (p+q+r) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hxy x) (hr x)))
      (abs_nonneg _)
  have hf (x) : |F x| ≤ |K| * (p+q+r) := (abs_of_nonneg (h x).1).trans_le
    ((h x).2.trans ((le_abs_self _).trans (hb x)))
  rw [← W.avg_add hp hq,← W.avg_add hxy hr,← W.avg_mul]
  exact W.avg_le hf hb (fun x => (h x).2)

theorem spinSum_nonneg (S : Finset Site) (γ : ℝ) (T : Set S) :
    0 ≤ spinSum S γ T := sum_nonneg fun _ _ => sq_nonneg _

theorem spinSum_mono (γ : ℝ) {T V : Set S} (h : V ⊆ T) :
    spinSum S γ V ≤ spinSum S γ T :=
  sum_le_sum_of_subset_of_nonneg (fun _ hv => Set.mem_toFinset.mpr (h (Set.mem_toFinset.mp hv)))
    (fun _ _ _ => sq_nonneg _)

def sideBudget (γ K E C δ A d : ℝ) : ℝ :=
  K * (C*δ + 1/C*(6*infiniteBubble γ^2) + E*(2*A) + 2*d)

def crossBudget (K E I A d : ℝ) (N D : ℕ) : ℝ :=
  K^2 * (A*E + d + A*noise I N D)

theorem avg_side (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hC : 0 < C)
    (hT : spinSum S γ T ≤ A) (hV : V ⊆ T) (hr : spinSum S γ (T \ V) ≤ d)
    (hd : ∀ v ∈ V, l+m < maxRadius v.val)
    (hm : (Cylinder.palmWeights hγ hs 0).Split (fun P => box r ∩ P) (fun P => P \ box l) δ)
    (hf : ∀ P, 0 ≤ f P ∧ f P ≤ 1) (hi : ∀ P, f (box r ∩ P) = f P)
    (hh : ∀ v ∈ V, (Cylinder.palmWeights hγ hs 0).avg (score S γ v m) ≤ G γ v.val * Z)
    (h : ∀ P, 0 ≤ F P ∧ F P ≤ sideEnvelope S γ K E (f P) m T V P) :
    let W := Cylinder.palmWeights hγ hs 0
    W.avg F ≤ K * (A*Z) * W.avg f + sideBudget γ K E C δ A d := by
  let W := Cylinder.palmWeights hγ hs 0
  have hx (P) : |sideScore S γ m V P * f P| ≤ chi γ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((abs_of_nonneg (hf P).1).trans_le
      (hf P).2)).trans (side_unit hγ hs _ _ _)
  have hy (P) : |E * visitScore S γ T P| ≤ E * chi γ := by
    rw [abs_mul,abs_of_nonneg hE]
    exact mul_le_mul_of_nonneg_left (visit_unit hγ hs _ _) hE
  have hu := avg_upper W hx hy (visit_unit hγ hs (T \ V)) K h
  rw [W.avg_mul] at hu
  have hf' : 0 ≤ W.avg f := tsum_nonneg fun P => mul_nonneg (W.nonneg P) (hf P).1
  have h₁ := side_mixed hγ hs hd hm zero_lt_one hC hf hi hh
  have h₂ := mul_le_mul_of_nonneg_left
    ((visit_score_avg hγ hs T).trans (mul_le_mul_of_nonneg_left hT zero_le_two)) hE
  have h₃ := (visit_score_avg hγ hs (T \ V)).trans (mul_le_mul_of_nonneg_left hr zero_le_two)
  have h₄ := mul_le_mul_of_nonneg_right ((spinSum_mono γ hV).trans hT) hZ
  apply hu.trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h₁.trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₄ hf') le_rfl) le_rfl)) h₂) h₃) hK)
  unfold sideBudget
  exact le_of_eq (by ring)

theorem avg_cross (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hI : 0 ≤ I)
    (hIR : InfraredMajorant γ I) (hE : 0 ≤ E) (hZ : 0 ≤ Z)
    (hT : spinSum S γ T ≤ A) (hr : spinSum S γ (T \ V) ≤ d)
    (hd : ∀ v ∈ T, D+N ≤ spinRadius S v) (hf : ∀ P, 0 ≤ f P ∧ f P ≤ 1)
    (h : ∀ P, 0 ≤ F P ∧ F P ≤ crossEnvelope S γ K Z E (f P) N T V P) :
    let W := Cylinder.palmWeights hγ hs 0
    W.avg F ≤ K^2 * (A*Z) * W.avg f + crossBudget K E I A d N D := by
  let W := Cylinder.palmWeights hγ hs 0
  have hn := spinSum_nonneg S γ T
  have hx (P) : |spinSum S γ T * (f P * Z + E)| ≤ spinSum S γ T * (Z+E) := by
    rw [abs_of_nonneg (mul_nonneg hn (add_nonneg (mul_nonneg (hf _).1 hZ) hE))]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left hZ (hf P).2) le_rfl) hn
  have hy (_P : Finset Site) : |spinSum S γ (T \ V)| ≤ spinSum S γ (T \ V) :=
    (abs_of_nonneg (spinSum_nonneg _ _ _)).le
  have hu := avg_upper W hx hy (hole_unit γ N T) (K^2) h
  have hb (P) : |Z * f P| ≤ Z :=
    (abs_of_nonneg (mul_nonneg hZ (hf P).1)).trans_le (mul_le_of_le_one_right hZ (hf P).2)
  simp only [mul_comm (f _) Z] at hu
  rw [W.avg_mul,W.avg_add hb (fun _ => le_rfl : ∀ _ : Finset Site, |E| ≤ |E|),
    W.avg_mul,W.avg_const,W.avg_const] at hu
  have hf' : 0 ≤ W.avg f := tsum_nonneg fun P => mul_nonneg (W.nonneg P) (hf P).1
  have hn' : 0 ≤ noise I N D := by unfold noise; positivity
  have hh := (hole_score_avg hγ hs hI hIR hd).trans (mul_le_mul_of_nonneg_right hT hn')
  apply hu.trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hT (add_nonneg (mul_nonneg hZ hf') hE)) hr) hh) (sq_nonneg _))
  unfold crossBudget
  exact le_of_eq (by ring)

end
end IsingLattice.Narrow
