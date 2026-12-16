import Ising4D.formal.PriceControl
import Ising4D.formal.PriceMoment

/-!
# Uniformity in the large finite volume

The finite set of retained marks is chosen at the given temperature.
Only then do we choose a common volume threshold for all those marks,
the two orientations, the temperatures of incident bonds, and the
tests of the real Palm set. The shell upper limits may still vary.
-/

namespace IsingLattice.Narrow
noncomputable section

open IsingCurrent Price Gest Finset Filter
open scoped Classical

variable {β γ B I K ξ ε Z H C δ θ η τ J : ℝ}
  {d r s M m N D i j A n l w k : ℕ}

theorem uniform_price (g : MarkScale β γ B I s M m N D)
    (hK : RootBound γ K) (hs : Summable (G γ))
    (hp : PinFamily γ i j ε ξ) (hx : 0 < ξ) (hε : 0 ≤ ε)
    (hpath : PathScales β B I J k m) (hJ : 0 ≤ J) (hk : k ≤ m)
    (hn : N < D) (hr : M+1 ≤ r) (hr' : r+2 ≤ i) (h₁ : 1 ≤ s) (hd : d ≤ s)
    (hi : s+2 ≤ i) (hj : i ≤ j) (hj' : j+m+1 ≤ D)
    (hw : D+N ≤ w) (hl : D+N ≤ l) (ha : 0 < A) (hA : A ≤ 2^n)
    (hτ : 0 < τ) (hZ : 0 ≤ Z)
    (hz : meanReciprocal γ k + 2*(J*pathProfile k m) + τ ≤ Z)
    (hz' : 2*(meanReciprocal γ k + 2*(J*pathProfile k m) + τ + ε) +
      hitLoss B I (4*K*ξ) m D + τ ≤ Z)
    (hC : 0 < C)
    (hm : (Cylinder.palmWeights g.lower hs 0).Split (fun P => box r ∩ P)
      (fun P => P \ box D) δ)
    (hθ : K^2*(H*Z) ≤ θ)
    (hη : sideBudget γ K (firstBound B I ε s M m N D) C δ H
      (discardBudget γ I (4*K*ξ) N D A n) ≤ η)
    (hη' : crossBudget K (priceError B I ε s M m N D) I H
      (discardBudget γ I (4*K*ξ) N D A n) N D ≤ η) :
    ∀ᶠ S : Finset Site in atTop, BandControl S γ H θ η g.lower hs d r N l w := by
  have h := g.displaced
  have hg := h.gap
  have hq : 0 < 4*K*ξ := mul_pos (mul_pos (by norm_num) hK.pos) hx
  have ht := hK.pins hp hs hx (show m ≤ i by have := g.width; omega)
    (l:=j+m) le_rfl A
  have hu := score_eventually (ε:=ε) h.top_nonneg h.tail_nonneg h.ir_nonneg h.infrared h.small
    g.lower hs g.upper (show 4*m ≤ D by omega) hq (box A) hτ
  have hv := mark_inverse_eventually hpath hJ hk g.lower hs g.upper (box A) hτ
  have hIR : InfraredMajorant γ I := fun x =>
    (mul_le_mul_of_nonneg_right (G_mono g.lower g.upper x) (sq_nonneg _)).trans (h.infrared x)
  filter_upwards [ht,hu,hv,eventually_ge_atTop ({0} : Finset Site)] with S hL hU hV hS
  have z : PriceAt S β γ B I K (4*K*ξ) ε Z d r s M m N D i j A := by
    refine ⟨g,hK,hs,hε,hZ,⟨by omega,hn⟩,⟨hr,hr',h₁,hd,hi,hj,by omega⟩,?_,?_⟩
    · intro a v ha' hd' hv' hq'
      exact hL a v ha' (hj'.trans_lt hd') hv' hq'
    · intro v _ hv' _
      exact (hV v (maxRadius_le.mp hv')).trans hz
  refine z.control g.lower hs h.ir_nonneg hIR hw hl hq.le ha hA hC hm ?_ hθ hη hη'
  intro v hd' hv' hq'
  let a : S := ⟨0,hS (mem_singleton_self _)⟩
  have hleg := z.legs a v (by simp [a,l1]) hd' hv' hq'
  have ht' := hU a v rfl (maxRadius_le.mp hv') hd'.le hq' hleg.reverse
  apply ht'.trans
  apply mul_le_mul_of_nonneg_left _ (G_nonneg g.lower v.val)
  linarith only [hV v (maxRadius_le.mp hv'),hz']

end
end IsingLattice.Narrow
