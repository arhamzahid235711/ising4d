import Ising4D.formal.ChargeMix
import Ising4D.formal.HalfBubble

/-!
# The two ordered upper estimates of the lattice proof

The error displays the local price and bubble transfers, the short
shell, the translated strip, and the capped test error separately.
These estimates do not use the matching total. That total is invoked
only in the final consequence for the disconnection mass.
-/

namespace IsingLattice.Charges

open Finset Filter Depleted Loss
open scoped Classical
noncomputable section

variable {β I M C δ d : ℝ} {a : Site} {r L R U J : ℕ}
  {V : Set Site → ℝ} {E A : Finset Site}

def upperError (β I M C δ d : ℝ) (r L R U : ℕ) (V : Set Site → ℝ) (w b : ℝ) : ℝ :=
  |priceMean β V r - w| * |infiniteBubble β - b| +
    priceMean β V r * (|bubble (G β) R - b| + 2*(bubble (G β) U - bubble (G β) R) +
      2*(250*I^2*(2*(L : ℝ)+1)/U)) + scoreError β M C δ d

theorem half_price (hβ : 0 ≤ β) (hV : ∀ F, 0 ≤ V F)
    (w b : ℝ) (r L R U : ℕ) (I M C δ d : ℝ) :
    2 * priceMean β V r * halfBudget β I L R U + scoreError β M C δ d ≤
      w * (infiniteBubble β - b) + upperError β I M C δ d r L R U V w b := by
  have he := le_abs_self ((priceMean β V r - w) * (infiniteBubble β - b))
  rw [abs_mul] at he
  have hm := mul_le_mul_of_nonneg_left (neg_le_abs (bubble (G β) R - b))
    (priceMean_nonneg hβ hV r)
  unfold upperError halfBudget
  linarith only [he,hm]

theorem inner_price (hβ : 0 ≤ β) (hV : ∀ F, 0 ≤ V F)
    (w b : ℝ) (r L R U : ℕ) (I M C δ d : ℝ) :
    2 * priceMean β V r * (bubble (G β) U - bubble (G β) R) + scoreError β M C δ d ≤
      upperError β I M C δ d r L R U V w b := by
  have h := priceMean_nonneg hβ hV r
  have hs : 0 ≤ 250*I^2*(2*(L : ℝ)+1)/U := by positivity
  unfold upperError
  linarith only [mul_nonneg (abs_nonneg (priceMean β V r - w)) (abs_nonneg (infiniteBubble β - b)),
    mul_nonneg h (abs_nonneg (bubble (G β) R - b)),mul_nonneg h hs]

/-- Position-dependent assumptions only. R excludes both short legs.
The cutoff radius is J and the local window radius is r. -/
structure Retained (β : ℝ) (a : Site) (A E : Finset Site) (V : Set Site → ℝ)
    (r L R J : ℕ) (d : ℝ) : Prop where
  root : a ∈ box L
  far : ∀ z ∈ A, z ∉ box R ∧ z-a ∉ box R
  strip : ∀ z ∈ A, z ∈ box J → maxRadius z + r ≤ J
  exterior : ∀ z ∈ A, -z ∈ E
  charge : ∀ z ∈ A, ChargeUpper β (a-z) r V
  exceptions : ∀ T : Finset Site, Disjoint T A → poles β a T ≤ d

theorem Retained.windows (h : Retained β a A E V r L R J d) :
    ∀ z ∈ (↑(box J) : Set Site), testWindow A r z ⊆ ↑(box J) := by
  intro z hz
  rw [testWindow]
  split
  · rename_i ha
    rintro _ ⟨x,hx,rfl⟩
    rw [shift_apply,mem_coe,← maxRadius_le]
    exact (maxRadius_add_le x z).trans (by
      have := h.strip z ha hz
      have hx' : maxRadius x ≤ r := maxRadius_le.mpr hx
      omega)
  · exact Set.empty_subset _

attribute [local instance 2000] siteOrder
local instance (priority := 3000) : LT Site := siteOrder.toLT
local instance (priority := 3000) : DecidableLT Site := siteOrder.toDecidableLT

theorem Retained.poles (h : Retained β a A E V r L R J d)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β I)
    (hR : R ≤ U) (hU : 0 < U) (H : Set Site)
    (hd : (∀ z ∈ H, z < 0) ∨ (∀ z ∈ H, 0 < z)) :
    Charges.poles β a (onSet H A) ≤ halfBudget β I L R U := by
  have hm (z) (hz : z ∈ onSet H A) : z ∈ A ∧ z ∈ H := mem_filter.mp hz
  refine ordered_half hβ hs hIR hR hU a h.root _ (fun z hz => h.far z (hm z hz).1) ?_
  exact hd.imp (fun hl z hz => hl z (hm z hz).2) (fun hl z hz => hl z (hm z hz).2)

theorem Retained.near (h : Retained β a A E V r L R J d) (hR : R ≤ U) (hl : J+L ≤ U) :
    Charges.poles β a (onSet {z | z < 0 ∧ z ∈ (↑(box J) : Set Site)} A) ≤
      bubble (G β) U - bubble (G β) R := by
  refine poles_band β a _ hR fun z hz => ?_
  have hmem (H : Set Site) (u) : u ∈ onSet H A → u ∈ A ∧ u ∈ H := mem_filter.mp
  have hm : z ∈ A ∧ z < 0 ∧ z ∈ box J := hmem _ _ hz
  have hs (x : Site) (hx : x ∈ box J) : x-a ∈ box U := by
    rw [← maxRadius_le,sub_eq_add_neg]
    refine (maxRadius_add_le x (-a)).trans ?_
    rw [maxRadius_neg]
    exact (Nat.add_le_add (maxRadius_le.mpr hx) (maxRadius_le.mpr h.root)).trans hl
  exact ⟨⟨(h.far _ hm.1).1,box_mono (by omega : J ≤ U) hm.2.2⟩,
    ⟨(h.far _ hm.1).2,hs z hm.2.2⟩⟩

/-- The full ordered upper bound and the omission estimate. Neither
the lower interaction bound nor a reciprocal estimate is assumed. -/
theorem ordered_upper (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β I)
    (hR : R ≤ U) (hU : 0 < U) (hl : J+L ≤ U)
    (hM : 0 < M) (hC : 0 < C) (hv : ∀ F, 0 ≤ V F ∧ V F ≤ M)
    (hm : (Cylinder.palmWeights hβ hs 0).Split (fun P => box r ∩ P) (fun P => E ∩ P) δ)
    (ha : Retained β a A E V r L R J d) (w b : ℝ) :
    let err := upperError β I M C δ d r L R U V w b
    let p := w * (infiniteBubble β - b)
    mean (palmLaw β 0) (first β 0 a) ≤ p + err ∧
    mean (palmLaw β 0) (last β 0 a) ≤ p + err ∧
    mean (palmLaw β 0) (omission β 0 a ↑(box J)) ≤ err := by
  have hn (F) := (hv F).1
  have hp := clipped_envelope hβ hs hn ha.charge
  have he := mixed_score hβ hs a hM hC hv ha.exterior hm ha.exceptions
  have hw : 0 ≤ 2 * priceMean β V r := mul_nonneg (by norm_num) (priceMean_nonneg hβ hn r)
  have hu (H : Set Site) (hd : (∀ z ∈ H, z < 0) ∨ (∀ z ∈ H, 0 < z)) :=
    (he H).trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left (ha.poles hβ hs hIR hR hU H hd) hw) _).trans
        (half_price hβ hn w b r L R U I M C δ d))
  refine ⟨(hp.first_le hβ hs 0).trans (hu _ (Or.inl fun _ hz => hz)),
    (hp.last_le hβ hs 0).trans (hu _ (Or.inr fun _ hz => hz)),?_⟩
  exact (hp.omission_le hβ hs 0 ha.windows).trans ((he _).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left (ha.near hR hl) hw) _).trans
      (inner_price hβ hn w b r L R U I M C δ d)))

/-- Model-specific implication to the coefficient three. The same
single-arm mixing bound controls both roots. The retained sets may
differ, as the exceptional near-leg tests are root-dependent. -/
theorem ordered_bound_three (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β I)
    (hR : R ≤ U) (hU : 0 < U) (hl : J+L ≤ U)
    (hM : 0 < M) (hC : 0 < C) (hv : ∀ F, 0 ≤ V F ∧ V F ≤ M)
    {l m : ℕ} {η ξ : ℝ}
    (hm : ∀ᶠ D : Finset Site in atTop, Cylinder.ArmTV hβ hs D (box l) (box m) δ)
    (hi : ∀ᶠ D : Finset Site in atTop,
      (Cylinder.armsWeights hβ hs 0 D).failure (Cylinder.innerMiss D (box r) (box l)) ≤ η)
    (ho : ∀ᶠ D : Finset Site in atTop,
      (Cylinder.armsWeights hβ hs 0 D).failure (Cylinder.outerExtra D (box m) E) ≤ ξ)
    {a' : Site} {A' : Finset Site}
    (ha : Retained β a A E V r L R J d) (ha' : Retained β a' A' E V r L R J d)
    (w b : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : upperError β I M C (2*δ+4*(η+ξ)) d r L R U V w b ≤ ε)
    (hIa : w * (infiniteBubble β - b) - ε ≤ freeInteraction β a 0 ∅)
    (hIa' : w * (infiniteBubble β - b) - ε ≤ freeInteraction β a' 0 ∅)
    (hI : |freeInteraction β a a' ∅ - w * (infiniteBubble β - b)| ≤ ε) :
    |mean (palmLaw β 0) (fun P => freeApart β a a' (retain 0 ↑(box J) P)) -
        (1 - 3 * (w * (infiniteBubble β - b)))| ≤
      9 * ε + G β (0-a) + G β (0-a') +
      total (ordinaryLaw β a) (ordinaryLaw β a') (ordinaryLaw β 0) +
      3 * second (ordinaryLaw β a) (ordinaryLaw β 0) +
      3 * second (ordinaryLaw β a') (ordinaryLaw β 0) := by
  have split := price_split hβ hs r l m E hm hi ho
  obtain ⟨u,v,z⟩ := ordered_upper hβ hs hIR hR hU hl hM hC hv split ha w b
  obtain ⟨u',v',z'⟩ := ordered_upper hβ hs hIR hR hU hl hM hC hv split ha' w b
  have hprice := add_le_add_left he (w * (infiniteBubble β - b))
  exact ordered_three hβ hs 0 a a' ↑(box J) hε
    (u.trans hprice) (v.trans hprice) hIa (z.trans he)
    (u'.trans hprice) (v'.trans hprice) hIa' (z'.trans he) hI

end
end IsingLattice.Charges
