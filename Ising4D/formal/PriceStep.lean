import Ising4D.formal.PriceFamily
import Ising4D.formal.PalmLower

/-!
# Disconnection closure with two scalar budgets

The reciprocal moment is an actual lattice conclusion. After choosing
the radii, one scalar bound multiplies the earlier survival. A separate
bound is required for all unconditional errors, including rejected
marks.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Price Charges Filter PalmEstimate Trail
open scoped Classical Topology

variable {β γ B C K U ε ξ θ : ℝ} {s M m N R n l D W d r P p A i : ℕ}

theorem reciprocal_near :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ t in 𝓝[>] 0, ∀ n : ℕ,
      meanReciprocal (betaC-t) n ≤ U / bubble (G (betaC-t)) n := by
  obtain ⟨c,hc,h⟩ := lower_tail (show (0:ℝ) ≤ 3/2 by norm_num) (by norm_num)
  refine ⟨max 0 (momentBudget c 1 (3/2)),le_max_left _ _,?_⟩
  filter_upwards [CutoffRange.eventually,h] with t ht hT n
  obtain ⟨hγ,_,hs⟩ := ht.subcritical
  have hp := zero_lt_one.trans_le (bubble_one _ (G_zero hγ) n)
  exact (meanReciprocal_le hγ hs hp hc (by norm_num : (1:ℝ)<3/2) (hT n)).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)

def QStep (γ : ℝ) (d W : ℕ) (θ : ℝ) : Prop :=
  ∀ e : Site, l1 e = 1 →
    qR γ e W - q γ ≤ θ * qR γ e d + θ / infiniteBubble γ

def qSlack (γ B C K ε ξ : ℝ)
    (s M m N R n l D W p A i : ℕ) : ℝ :=
  infiniteBubble γ * (2*(K*pathProfile n m) + priceError B C ε s M m N R) +
    priceDiscard γ C ξ l p N A i + routeError K l D W

theorem MarkScale.qstep (g : MarkScale β γ B C s M m N R)
    (g₀ : PathScales β B C K n m) (g₁ : PathScales β B C K l D)
    (g₂ : PathScales β B C K D W) (hK : 0 ≤ K)
    (hs : Summable (G γ)) (hir : InfraredMajorant γ C)
    (hε : 0 ≤ ε) (hx : 0 < ξ) (pins : PinFamily γ r P ε ξ)
    (hn : n ≤ m) (hd : d ≤ s) (hL : s ≤ l)
    (hl : l ≤ D) (hD : D ≤ W) (hR : R ≤ l)
    (hm : m ≤ r) (hroom : s+2 ≤ r) (hr : r ≤ P) (hp : P+m ≤ p)
    (hpos : 0 < p) (hlp : 1+p ≤ l) (hN : N ≤ l)
    (hA : 0 < A) (hi : A ≤ 2^i)
    (hmom : meanReciprocal γ n ≤ U / bubble (G γ) n)
    (hlead : (infiniteBubble γ - bubble (G γ) p) * (U / bubble (G γ) n) ≤ θ)
    (hslack : qSlack γ B C K ε ξ s M m N R n l D W p A i ≤ θ / infiniteBubble γ) :
    QStep γ d W θ := by
  intro e he
  let V := priceSet γ ξ e l N A
  have hγ := g.lower
  have hq := pins.q_products hγ hs hx he hm hroom hr hp hlp N A
  have ht := (g.qroughstep g₀ g₁ g₂ hK hs hε e he hn hd hL hl hD hR V
    (fun _ h _ => priceSet_far h) hq).2
  have hpe := (Nat.add_le_add_right ((maxRadius_le_l1 e).trans he.le) p).trans hlp
  have hp₀ : maxRadius 0 + p ≤ l := by simp only [maxRadius_zero]; omega
  have ht₀ : 0 ≤ pairTail γ 0 e l := pairRange_nonneg hγ _ _ _
  have ht₁ := pairTail_bubble hγ hs _ _ hp₀ hpe
  have ht₂ : pairTail γ 0 e l ≤ infiniteBubble γ :=
    ht₁.trans (sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hm₀ := meanReciprocal_nonneg hγ n
  have hpr := (mul_le_mul ht₁ hmom hm₀ (ht₀.trans ht₁)).trans hlead
  have hsl := pairReject_shell hγ hs hir hx.le hpos hpe hN hA hi
  have hu : qR γ e d ≤ 1 := localQ_le_one hγ hs _ _
  have hv : 0 ≤ qR γ e d := localQ_nonneg hγ _ _
  have hh : 0 ≤ 2*(K*pathProfile n m) := by unfold pathProfile; positivity
  have hz := mul_le_mul_of_nonneg_right hpr hv
  have ho := mul_le_mul ht₂
    (add_le_add (mul_le_of_le_one_left hh hu) le_rfl)
    (add_nonneg (mul_nonneg hv hh) (g.price_nonneg hε)) (ht₀.trans ht₂)
  unfold qSlack at hslack
  dsimp only [V] at ht
  linarith only [ht,hsl,hslack,hz,ho]

end
end IsingLattice
