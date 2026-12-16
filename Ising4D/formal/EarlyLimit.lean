import Ising4D.formal.CutCosts
import Ising4D.formal.Unread
import Ising4D.formal.LocalQ

/-!
# Early observation and the endpoint distribution on the free lattice

The finite probability of disconnection in a box agrees with the
weighted cylinder numerator after zero extension. For a nonnegative
bounded test, a single-current product comparison at the early cut
suffices. The estimate passes to the free net at fixed temperature
before dividing by the full disconnection probability.
-/

namespace IsingLattice.FreeEndpoint

noncomputable section

open IsingCurrent Detector CurrentSwitch Finset Filter IsingLattice.Endpoint
open scoped Topology

theorem box_forbidden (S : Finset Site) (s : ℕ) :
    (fun e : bonds S => e.val ∉ bonds (box s)) =
      above (spinGraph S) (spinRadius S) s := by
  funext e
  have hf := (mem_bonds.mp e.property).2
  change (e.val ∉ bonds (box s)) = (s < maxRadius e.val.1 ∨ s < maxRadius e.val.2)
  simp only [mem_bonds,hf,and_true,← maxRadius_le]
  exact propext (by omega)

/-- The sites outside S are isolated, including when the observation box
itself is larger than S. -/
theorem joins_restrict (S : Finset Site) (N : Counts (bonds S)) (I : bonds S → Prop)
    (a b : S) : Joins (graph S) N I a b ↔ Joins (spinGraph S) N I a b := by
  constructor
  · intro h P hp
    let T := fun x : Site => ∃ hx : x ∈ S, P ⟨x,hx⟩
    have ht (x : S) : T x.val ↔ P x :=
      ⟨fun ⟨_,p⟩ => p, fun p => ⟨x.property,p⟩⟩
    have hc : ClosedFor (graph S) N I T := fun e hN hi =>
      (ht ((spinGraph S).left e)).trans ((hp e hN hi).trans (ht ((spinGraph S).right e)).symm)
    exact (ht a).symm.trans ((h T hc).trans (ht b))
  · exact fun h P hp => h (fun x => P x.val) (fun e he hi => hp e he hi)

/-- A fixed endpoint pair, before summing either label. -/
theorem finiteLocalJ_in (β : ℝ) (S : Finset Site) (s : ℕ) (a x b y : S) :
    finiteLocalJ β (box s) a x b y S =
      pairEvent (spinGraph S) (fun _ => β) a x b y (Local (spinGraph S) (spinRadius S) s a b) := by
  let i := spinInclusion S
  have hβ : pad i.edges (fun _ => β) = fun _ => β :=
    funext fun e => pad_image i.edges (fun _ => β) e
  have hn (n : Counts (bonds S)) : pad i.edges n = n := funext fun e => pad_image i.edges n e
  change finiteLocalJ β (box s) (i.vertices a) (i.vertices x) (i.vertices b) (i.vertices y) S = _
  unfold finiteLocalJ eventMass pairEvent
  have hp := i.pairW_pad (fun _ => β) (fun _ => β) (pair a x) (pair b y)
  rw [hβ,pad_pair,pad_pair] at hp
  rw [hp,box_forbidden]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  change onTotal (fun N => ¬ Joins (graph S) N _ a.val b.val) (fun _ _ => 1)
    (pad i.edges n) (pad i.edges m) = _
  rw [hn n,hn m,onTotal,eventTest,Local,joins_restrict S (n+m) _ a b]

theorem finiteLocalQ_in (β : ℝ) (S : Finset Site) (s : ℕ) (a b : S) (ha : a.val = 0) :
    finiteLocalQ β b (box s) S =
      massAt (spinGraph S) (fun _ => β) (chi β)⁻¹ a b
        (Local (spinGraph S) (spinRadius S) s a b) := by
  have hz (p : Site × Site) (hp : p ∉ S ×ˢ S) : restrictedLocalJ β b (box s) S p = 0 :=
    if_neg fun h => hp (mem_product.mpr ⟨h.2.1,h.2.2.2⟩)
  rw [finiteLocalQ,tsum_eq_sum hz,sum_product,← sum_coe_sort,div_eq_inv_mul,← inv_pow,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [restrictedLocalJ,if_pos ⟨ha ▸ a.property,x.property,b.property,y.property⟩,← ha,
    finiteLocalJ_in β S s a x b y]

variable {β C : ℝ}

/-- Two inner tests may jointly inspect the colours. The single-current
inputs use a common reference root z for the outer counts. -/
theorem pair_from_product (hβ : 0 ≤ β) (hs : Summable (G β))
    (S : Finset Site) (a b z : S) {s N : ℕ} {δ : ℝ}
    (ha : OneProduct (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a z s N δ)
    (hb : OneProduct (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ b z s N δ) :
    PairMix (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a b s N
      (4*δ + 2*(1-finiteTotal β S a b (fun _ => 1))) := by
  have hw := inv_nonneg.mpr (chi_pos hβ hs).le
  have hr := row_bound hβ hs S
  have hn (u : S) : 0 ≤ row (spinGraph S) (fun _ => β) (chi β)⁻¹ u :=
    sum_nonneg fun _ _ => mul_nonneg hw (correlation_nonneg _ _ _ (fun _ => hβ))
  have hp := pair_mix _ _ _ _ a b (fun _ => hβ) hw (hr a) (hr b)
    (OneProduct.toMix _ _ _ _ (fun _ => hβ) hw (hr a) (hr z) ha)
    (OneProduct.toMix _ _ _ _ (fun _ => hβ) hw (hr b) (hr z) hb)
  intro U F hu hf bu bf
  apply (hp U F hu hf bu bf).trans
  rw [finiteTotal_in S a b,total_rows]
  linarith only [mul_le_of_le_one_left (hn b) (hr a),mul_le_of_le_one_right (hn a) (hr b)]
/-- A single-colour comparison with a common exterior reference at
each finite volume. The reference may depend on the volume. -/
def ProductAt (β : ℝ) (e : Site) (s N : ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ S : Finset Site in atTop, ∀ a b : S, a.val = 0 → b.val = e →
    ∃ z : S, OneProduct (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a z s N δ ∧
      OneProduct (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ b z s N δ

theorem early_limit (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β C)
    (e : Site) (he : l1 e = 1) (s N : ℕ) (hN : 1 ≤ N) {δ : ℝ}
    (h : ProductAt β e s N δ) (f : Site → ℝ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) :
    limitApart β e f ≤ qR β e s * limitTotal β e f + (4*δ + 4*nearCost β C N) := by
  have hsum := majorant_bounded (G_nonneg hβ) hs
    (fun v => by rw [abs_of_nonneg (hf v)]; exact hf' v) (e-0)
  have hv := finiteApart_tendsto hβ 0 e f hsum
  have ht := finiteTotal_tendsto hβ 0 e f hsum
  have hm := finiteTotal_tendsto hβ 0 e _ (majorant_one (G_nonneg hβ) hs _)
  rw [sub_zero] at hv ht hm
  rw [limitTotal_one hβ hs e] at hm
  have htarget := ((finiteLocalQ_tendsto hβ hs e (box s)).mul ht).add
    (((hm.const_sub 1).const_mul 2).const_add (4*δ) |>.add_const (4*nearCost β C N))
  rw [sub_self,mul_zero,add_zero] at htarget
  apply le_of_tendsto_of_tendsto hv htarget
  filter_upwards [h,eventually_site 0,eventually_site e] with S hS h0 he'
  let a : S := ⟨0,h0⟩
  let b : S := ⟨e,he'⟩
  obtain ⟨z,hz,hz'⟩ := hS a b rfl rfl
  have ha : spinRadius S a ≤ N := by simp [spinRadius,a]
  have hb : spinRadius S b ≤ N := (maxRadius_le_l1 e).trans (he.le.trans hN)
  have hpair := pair_from_product hβ hs S a b z hz hz'
  have hu := unread_cost hβ hs hIR S a b N ha hb
  have hbound := early_bound _ _ _ (embedSites S) _ a b (spinRadius_height S) ha hb
    (fun _ => hβ) (full_mass_bound hβ hs S a b) hpair f hf hf'
  rw [← finiteApart_in hβ S a b,← finiteTotal_in S a b,← finiteLocalQ_in β S s a b rfl] at hbound
  exact hbound.trans (add_le_add le_rfl (add_le_add le_rfl (show 2*_ ≤ 4*nearCost β C N by
    linarith only [hu])))

/-- The first-order one-sided comparison at an early radius. A bound for
qR relative to q is required separately for each of the eight directions.
The product errors and the loss of unread labels are divided by q once. -/
theorem conditioned_early (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β C)
    (s N : ℕ) (hN : 1 ≤ N) {δ K : ℝ} (hp : ∀ e, l1 e = 1 → qR β e s ≤ K * q β)
    (h : ∀ e, l1 e = 1 → ProductAt β e s N δ)
    (f : Site → ℝ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) :
    conditionedEndpoint β f ≤
      K * unrestrictedEndpoint β f + (4*δ + 4*nearCost β C N) / q β := by
  let c := 4*δ + 4*nearCost β C N
  have he (e : Site) (h₁ : l1 e = 1) :
      limitApart β e f ≤ K * q β * limitTotal β e f + c := by
    have htot : 0 ≤ limitTotal β e f := by
      apply div_nonneg _ (sq_nonneg _)
      exact tsum_nonneg fun p => mul_nonneg (hf _)
        (mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _))
    exact (early_limit hβ hs hIR e h₁ s N hN (h e h₁) f hf hf').trans
      (add_le_add (mul_le_mul_of_nonneg_right (hp e h₁) htot) le_rfl)
  have hd : directions (fun e => limitApart β e f) ≤
      K * q β * directions (fun e => limitTotal β e f) + 8 * c := by
    unfold directions
    rw [mul_sum,show 8*c = ∑ _ : Fin 4, (c+c) by simp; ring,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact (add_le_add (he _ (l1_step i)) (he _ ((l1_one _).mpr ⟨i,Or.inr rfl⟩))).trans_eq
      (by ring)
  have hq := q_pos hβ hs
  rw [conditionedEndpoint,← avg_apart,← avg_total,div_le_iff₀ hq]
  rw [add_mul,div_mul_cancel₀ _ hq.ne']
  exact (div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by unfold c; ring)

end
end IsingLattice.FreeEndpoint
