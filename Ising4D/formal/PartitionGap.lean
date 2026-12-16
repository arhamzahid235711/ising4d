import Ising4D.formal.AnnulusRate

/-!
# Partition functions and sourceless mixing across an annulus

The gap can be translated even when its centre is deleted. The support
sets are arbitrary subsets of the two sides. We never charge their
cardinalities. The same error applies with either side chosen as the
test support and remains valid for partial reductions on the other side.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical

variable {E V : Type*}

/-- One distinguished endpoint suffices for the whole-component
exchange used in the partition function comparison. -/
def bondStarts (G : Bonds E V) (I : E → Prop) (x : V) : Prop :=
  ∃ e, I e ∧ G.left e = x

def SpansGap (G : Bonds E V) (d : V → ℕ) (m M : ℕ) (I O : E → Prop) : Prop :=
  ((∀ e, I e → d (G.left e) ≤ m) ∧ (∀ e, O e → M ≤ d (G.left e))) ∨
  ((∀ e, I e → M ≤ d (G.left e)) ∧ (∀ e, O e → d (G.left e) ≤ m))

theorem SpansGap.disjoint {G : Bonds E V} {d : V → ℕ} {m M : ℕ} {I O : E → Prop}
    (h : SpansGap G d m M I O) (hg : m < M) : ∀ e, I e → ¬ O e := by
  intro e hi ho
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact not_le_of_gt hg ((h2 e ho).trans (h1 e hi))
  · exact not_le_of_gt hg ((h1 e hi).trans (h2 e ho))

theorem SpansGap.outside {G : Bonds E V} {d : V → ℕ} {m M : ℕ} {I O : E → Prop}
    (h : SpansGap G d m M I O) (e : E) (he : ¬ Detector.belt G d (m+1) (M-1) e)
    (hm : 0 < M) : ¬(I e ∨ O e) := by
  have hl : m < d (G.left e) ∧ d (G.left e) < M := by
    unfold Detector.belt Detector.above Detector.below at he
    omega
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact not_or.mpr ⟨fun hi => not_le_of_gt hl.1 (h1 e hi), fun ho => not_le_of_gt hl.2 (h2 e ho)⟩
  · exact not_or.mpr ⟨fun hi => not_le_of_gt hl.2 (h1 e hi), fun ho => not_le_of_gt hl.1 (h2 e ho)⟩

theorem SpansGap.crosses {G : Bonds E V} {d : V → ℕ} {m M : ℕ} {I O : E → Prop}
    (h : SpansGap G d m M I O) (N : Counts E)
    (hc : ¬Separated G N (bondStarts G I) (bondStarts G O)) :
    ¬Separated G N (fun z => d z ≤ m) (fun w => M ≤ d w) := by
  unfold Separated Touch at hc
  push_neg at hc
  obtain ⟨_,⟨e,hi,rfl⟩,_,⟨f,ho,rfl⟩,hp⟩ := hc
  intro hs
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact hs _ (h1 e hi) ⟨_,h2 f ho,hp⟩
  · exact hs _ (h2 f ho) ⟨_,h1 e hi,hp.symm⟩

/-- Only scale and homogeneous spin data are bundled here. In
particular there is no assumption on the partition ratio or on TV. -/
structure GapScale (β B C : ℝ) (m M : ℕ) : Prop where
  top_nonneg : 0 ≤ β
  tail_nonneg : 0 ≤ B
  ir_nonneg : 0 ≤ C
  infrared : InfraredMajorant β C
  small : CrossingReady β B m
  large : CrossingReady β B M
  gap : 32*m ≤ M

theorem uniform_gapScale {β A B C c : ℝ} (h : SharpEnvelope β A B c)
    (hIR : InfraredMajorant β C) (hC : 0 ≤ C) :
    ∃ m₀ : ℕ, ∀ m M : ℕ, m₀ ≤ m → 32*m ≤ M → GapScale β B C m M := by
  obtain ⟨m₀,h0⟩ := eventually_atTop.mp (eventually_crossingReady h)
  exact ⟨m₀,fun m M hm hg =>
    ⟨h.positive.le,h.constant_nonneg,hC,hIR,h0 m hm,h0 M (by omega),hg⟩⟩

variable {β B C : ℝ} {m M : ℕ}

theorem GapScale.lt (g : GapScale β B C m M) : m < M := by
  have hg := g.gap
  have hm := g.small.pos
  omega

theorem GapScale.error_nonneg (g : GapScale β B C m M) : 0 ≤ gapError B C m M := by
  have h1 := g.small.log_one
  have h2 := g.large.log_one
  have h3 := neutralFactor_nonneg g.tail_nonneg g.ir_nonneg
  unfold gapError
  positivity

theorem GapScale.support_crossing (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ) (I O : bonds S → Prop)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hk : ∀ e, 0 ≤ k e) (hvk : ∀ e, k e ≤ β)
    (hjk : ∀ e, ¬(I e ∨ O e) → j e = k e)
    (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O) :
    pairW (spinGraph S) j k 0 0 (onTotal (fun N =>
      ¬Separated (spinGraph S) N (bondStarts (spinGraph S) I) (bondStarts (spinGraph S) O))
         (fun _ _ => 1)) ≤ gapError B C m M := by
  have h := annulus_cost g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared m M
    g.small g.large g.gap S o j k hj hub hk hvk
    (fun e he => hjk e (hio.outside e he g.large.pos))
  apply le_trans _ h
  apply pairW_mono _ _ _ _ _ hj hk (onTotal_one_bound _) (onTotal_one_bound _)
  intro n l _ _
  unfold onTotal
  split
  next hc => rw [if_pos (hio.crosses _ hc)]
  · split <;> simp

theorem GapScale.deletion_crossing (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ) (I O : bonds S → Prop)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O) :
    pairW (spinGraph S) j (eraseBonds (fun e => I e ∨ O e) j) 0 0
      (onTotal (fun N => ¬Separated (spinGraph S) N
        (bondStarts (spinGraph S) I) (bondStarts (spinGraph S) O)) (fun _ _ => 1)) ≤
      gapError B C m M := by
  apply g.support_crossing S o j _ I O hj hub (eraseBonds_nonneg _ j hj) _ _ hio
  · intro e
    by_cases h : I e ∨ O e
    · simpa only [eraseBonds,replaceOn,if_pos h] using g.top_nonneg
    · simpa only [eraseBonds,replaceOn,if_neg h] using hub e
  · intro e he
    simp only [eraseBonds,replaceOn,if_neg he]


/-- Inverting the retained fraction and controlling the additive
logarithmic cost. -/
theorem inverse_defect_cost {r ε : ℝ} (hl : 1-ε ≤ r) (hr : r ≤ 1) (he : ε ≤ 1/2) :
    1 ≤ r⁻¹ ∧ r⁻¹ ≤ (1-ε)⁻¹ ∧ 0 ≤ Real.log r⁻¹ ∧ Real.log r⁻¹ ≤ 2 * ε := by
  have hp : 0 < 1-ε := by linarith only [he]
  have hp' := hp.trans_le hl
  have h1 : 1 ≤ r⁻¹ := by simpa using (inv_le_inv₀ zero_lt_one hp').mpr hr
  have h2 := (inv_le_inv₀ hp' hp).mpr hl
  refine ⟨h1,h2,Real.log_nonneg h1,?_⟩
  have h0 : 0 ≤ ε := by linarith only [hl,hr]
  have h3 : (1-ε)⁻¹ ≤ 1 + 2*ε := by
    rw [← one_div, div_le_iff₀ hp]
    nlinarith only [mul_nonneg h0 (sub_nonneg.mpr he)]
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hp')).trans (by linarith only [h2,h3])

/-- The two-sided ratio in (partgap), plus its logarithmic form. -/
theorem GapScale.partition_gap (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ) (I O : bonds S → Prop)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O)
    (he : gapError B C m M ≤ 1/2) :
    let H := spinGraph S
    let k := eraseBonds (fun e => I e ∨ O e) j
    let r := Z H j 0 * Z H k 0 / (Z H (eraseBonds I j) 0 * Z H (eraseBonds O j) 0)
    1 ≤ r ∧ r ≤ (1-gapError B C m M)⁻¹ ∧ 0 ≤ Real.log r ∧ Real.log r ≤ 2 * gapError B C m M := by
  let H := spinGraph S
  have h := partition_bounds H j I O (bondStarts H I) (bondStarts H O) hj
    (hio.disjoint g.lt) (fun e hi => ⟨e,hi,rfl⟩) (fun e ho => ⟨e,ho,rfl⟩)
  have hd := g.deletion_crossing S o j I O hj hub hio
  have h' := inverse_defect_cost ((sub_le_sub_left hd 1).trans h.1) h.2 he
  rw [inv_div, mul_comm (Z H (eraseBonds O j) 0)] at h'
  exact h'

/-- Partial reductions lose no more than the full-deletion crossing
probability. The retained fraction stays unnormalised here. -/
theorem GapScale.partial_defect (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ) (I O : bonds S → Prop)
    (hk : ∀ e, 0 ≤ k e) (hkj : k ≤ j) (hub : ∀ e, j e ≤ β)
    (ho : ∀ e, ¬O e → k e = j e) (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O) :
    1 - gapError B C m M ≤ partition_ratio (spinGraph S) j k I ∧
      partition_ratio (spinGraph S) j k I ≤ 1 := by
  have hx := partition_ratio_crossing (spinGraph S) j k I O
    (bondStarts (spinGraph S) I) (bondStarts (spinGraph S) O) hk hkj ho (hio.disjoint g.lt)
    (fun e hi => ⟨e,hi,rfl⟩) (fun e ht => ⟨e,ht,rfl⟩)
  have hd := g.deletion_crossing S o j I O (fun e => (hk e).trans (hkj e)) hub hio
  exact ⟨sub_le_comm.mp (hx.trans hd),
    partition_ratio_le_one _ _ _ _ hk hkj (fun e hi => ho _ (hio.disjoint g.lt e hi))⟩

/-- The actual multiplier in (sgdom) for either choice of observed side. -/
theorem GapScale.partial_ratio_gap (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ) (I O : bonds S → Prop)
    (hk : ∀ e, 0 ≤ k e) (hkj : k ≤ j) (hub : ∀ e, j e ≤ β)
    (ho : ∀ e, ¬O e → k e = j e) (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O)
    (he : gapError B C m M ≤ 1/2) :
    let r := (partition_ratio (spinGraph S) j k I)⁻¹
    1 ≤ r ∧ r ≤ (1-gapError B C m M)⁻¹ ∧ 0 ≤ Real.log r ∧ Real.log r ≤ 2 * gapError B C m M := by
  have h := g.partial_defect S o j k I O hk hkj hub ho hio
  exact inverse_defect_cost h.1 h.2 he

/-- Domination applies to every bounded nonnegative test on I and every
source set. No positivity of its associated correlation is required. -/
theorem GapScale.sgdom_gap (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ) (I O : bonds S → Prop)
    (hk : ∀ e, 0 ≤ k e) (hkj : k ≤ j) (hub : ∀ e, j e ≤ β)
    (ho : ∀ e, ¬O e → k e = j e) (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O)
    (he : gapError B C m M ≤ 1/2)
    (A : Bits S) (F : Counts (bonds S) → ℝ) {L : ℝ}
    (hF : Observes I F) (hpos : ∀ n, 0 ≤ F n) (hb : ∀ n, |F n| ≤ L) :
    observe (spinGraph S) k A F ≤
      (1-gapError B C m M)⁻¹ * observe (spinGraph S) j A F := by
  have h := g.partial_defect S o j k I O hk hkj hub ho hio
  have hp : 0 < 1-gapError B C m M := by linarith only [he]
  have h1 := sgdom (spinGraph S) j k I A F hk hkj
    (fun e hi => ho _ (hio.disjoint g.lt e hi)) hF hpos hb
  rw [← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_right h.1 (observe_nonneg _ _ _ hk hpos)).trans h1


/-- Signed tests of the observed counts together with the endpoint,
including different deletion masks. No division by a terminal mass.
The incoming h is unchanged even for k. -/
theorem GapScale.terminal_gap (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ) (I O : bonds S → Prop)
    (hk : ∀ e, 0 ≤ k e) (hkj : k ≤ j) (hub : ∀ e, j e ≤ β)
    (ho : ∀ e, ¬O e → k e = j e) (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O)
    (U T : Set S) (a : S) (h : S → ℝ) (F : S → Counts (bonds S) → ℝ)
    (hut : U ⊆ T) (hh : ∀ y, 0 ≤ h y) (hF : ∀ y, Observes I (F y))
    (hb : ∀ y n, |F y n| ≤ 1) :
    |terminalObserve (spinGraph S) j U a h F - terminalObserve (spinGraph S) k T a h F| ≤
      terminalRow (spinGraph S) j U a h - terminalRow (spinGraph S) k T a h +
      2 * gapError B C m M * terminalRow (spinGraph S) k T a h := by
  have hd := g.deletion_crossing S o j I O (fun e => (hk e).trans (hkj e)) hub hio
  apply (terminal_tv_crossing (spinGraph S) j k I O (bondStarts _ I) (bondStarts _ O)
    U T a h F hk hkj ho (hio.disjoint g.lt) (fun e hi => ⟨e,hi,rfl⟩)
    (fun e ht => ⟨e,ht,rfl⟩) hut hh hF hb).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd zero_le_two)
    (terminalRow_nonneg _ _ _ _ _ hk hh))

/-- For a growing test bound L > 0 the error is explicitly multiplied
by L, including the change in total mass. -/
theorem GapScale.terminal_gap_scaled (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ) (I O : bonds S → Prop)
    (hk : ∀ e, 0 ≤ k e) (hkj : k ≤ j) (hub : ∀ e, j e ≤ β)
    (ho : ∀ e, ¬O e → k e = j e) (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O)
    (U T : Set S) (a : S) (h : S → ℝ) (F : S → Counts (bonds S) → ℝ)
    (hut : U ⊆ T) (hh : ∀ y, 0 ≤ h y) (hF : ∀ y, Observes I (F y))
    {L : ℝ} (hL : 0 < L) (hb : ∀ y n, |F y n| ≤ L) :
    |terminalObserve (spinGraph S) j U a h F - terminalObserve (spinGraph S) k T a h F| ≤
      L * (terminalRow (spinGraph S) j U a h - terminalRow (spinGraph S) k T a h +
      2 * gapError B C m M * terminalRow (spinGraph S) k T a h) := by
  let H := fun y n => L⁻¹ * F y n
  have hr (y : S) : Observes I (H y) :=
    fun n l he => congrArg (fun t => L⁻¹ * t) (hF y n l he)
  have hh' (y n) : |H y n| ≤ 1 := by
    rw [show H y n = F y n / L from (div_eq_inv_mul _ _).symm, abs_div, abs_of_pos hL]
    exact (div_le_one hL).mpr (hb y n)
  have he (j' : bonds S → ℝ) (U' : Set S) :
      terminalObserve (spinGraph S) j' U' a h H =
        L⁻¹ * terminalObserve (spinGraph S) j' U' a h F := by
    rw [terminalObserve_eq_sum,terminalObserve_eq_sum,mul_sum]
    apply sum_congr rfl
    intro y _
    unfold H
    rw [observe_const_mul, mul_left_comm]
  have hu := g.terminal_gap S o j k I O hk hkj hub ho hio U T a h H hut hh hr hh'
  rw [he, he, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hL), ← div_eq_inv_mul,
    div_le_iff₀ hL, mul_comm] at hu
  exact hu

/-- Joint TV for one sourceless current. F may be any function of
the two restrictions, including a non-product test. -/
theorem GapScale.sourceless_gap (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ) (I O : bonds S → Prop)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O)
    (F : Counts (bonds S) → Counts (bonds S) → ℝ)
    (hF : ∀ x y x' y', (∀ e, I e → x e = x' e) → (∀ e, O e → y e = y' e) →
      F x y = F x' y') {L : ℝ} (hb : ∀ x y, |F x y| ≤ L) :
    |observe (spinGraph S) j 0 (fun n => F n n) - pairW (spinGraph S) j j 0 0 F| ≤
      2 * L * gapError B C m M := by
  have h := sourceless_mixing (spinGraph S) j I O (bondStarts _ I) (bondStarts _ O) hj
    (fun e hi => ⟨e,hi,rfl⟩) (fun e ho => ⟨e,ho,rfl⟩) F hF hb
  rw [pairW_first_test _ _ _ _ _ (fun n => F n n) (fun n => hb n n),
    correlation_zero _ _ hj, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (g.support_crossing S o j j I O hj hub hj hub (fun _ _ => rfl) hio)
    (mul_nonneg zero_le_two ((abs_nonneg _).trans (hb 0 0))))

/-- Splitting a tested set into two pieces uses the intermediate
graphs on the second piece. The pieces need not be disjoint. -/
theorem partition_ratio_union [Fintype E] [DecidableEq V] (G : Bonds E V)
    (j k : E → ℝ) (I H : E → Prop) (hj : ∀ e, 0 ≤ j e) (hk : ∀ e, 0 ≤ k e) :
    partition_ratio G j k (fun e => I e ∨ H e) =
    partition_ratio G j k I * partition_ratio G (eraseBonds I j) (eraseBonds I k) H := by
  have he (l : E → ℝ) :
      eraseBonds H (eraseBonds I l) = eraseBonds (fun e => I e ∨ H e) l := by
    funext e
    by_cases hi : I e <;> by_cases hh : H e <;> simp [eraseBonds,replaceOn,hi,hh]
  have h1 := (Z_pos G _ (eraseBonds_nonneg I j hj)).ne'
  have h2 := (Z_pos G _ (eraseBonds_nonneg I k hk)).ne'
  have h3 := (Z_pos G j hj).ne'
  have h4 := (Z_pos G _ (eraseBonds_nonneg (fun e => I e ∨ H e) k hk)).ne'
  unfold partition_ratio
  rw [he,he]
  field_simp
  ring

/-- The logarithmic cost adds over finitely many such comparisons. -/
theorem partition_log_cost {ι : Type*} (s : Finset ι) (r ε : ι → ℝ)
    (h : ∀ i ∈ s, 1 ≤ r i ∧ Real.log (r i) ≤ 2 * ε i) :
    0 ≤ Real.log (∏ i ∈ s, r i) ∧ Real.log (∏ i ∈ s, r i) ≤ 2 * ∑ i ∈ s, ε i := by
  rw [Real.log_prod _ _ (fun i hi => (zero_lt_one.trans_le (h i hi).1).ne'), mul_sum]
  exact ⟨sum_nonneg fun i hi => Real.log_nonneg (h i hi).1, sum_le_sum fun i hi => (h i hi).2⟩


/-- For arbitrary source sets the strength comparison still applies to
signed observations. The first difference on the right is the raw loss
of source mass. -/
theorem GapScale.sgdom_gap_tv (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ) (I O : bonds S → Prop)
    (hk : ∀ e, 0 ≤ k e) (hkj : k ≤ j) (hub : ∀ e, j e ≤ β)
    (ho : ∀ e, ¬O e → k e = j e) (hio : SpansGap (spinGraph S) (radiusAt S o) m M I O)
    (A : Bits S) (F : Counts (bonds S) → ℝ)
    (hF : Observes I F) (hb : ∀ n, |F n| ≤ 1) :
    |observe (spinGraph S) j A F - observe (spinGraph S) k A F| ≤
      correlation (spinGraph S) j A - correlation (spinGraph S) k A +
      2 * gapError B C m M * correlation (spinGraph S) k A := by
  have h := g.partial_defect S o j k I O hk hkj hub ho hio
  apply (sgdom_tv (spinGraph S) j k I A F hk hkj
    (fun e hi => ho _ (hio.disjoint g.lt e hi)) hF hb).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_comm.mp h.1) zero_le_two) (correlation_nonneg _ _ _ hk))

theorem radiusAt_height (S : Finset Site) (o : Site) :
    Detector.Height (spinGraph S) (radiusAt S o) := by
  intro e
  have h := spinRadius_height (S.map (shift (-o))) ((spinShiftInclusion S (-o)).edges e)
  unfold radiusAt
  simp only [sub_eq_add_neg]
  exact h

/-- If the two reductions are specified by incidence to a site on a given
side, use the neighboring integer radii for the ratio estimates. -/
theorem spansGap_of_incidence {G : Bonds E V} {d : V → ℕ} {I O : E → Prop}
    (hd : Detector.Height G d)
    (hi : ∀ e, I e → d (G.left e) ≤ m ∨ d (G.right e) ≤ m)
    (ho : ∀ e, O e → M ≤ d (G.left e) ∨ M ≤ d (G.right e)) :
    SpansGap G d (m+1) (M-1) I O := by
  left
  constructor
  · intro e he
    have hx := hi e he
    have h := hd e
    omega
  · intro e he
    have hx := ho e he
    have h := hd e
    omega

end
end IsingLattice
