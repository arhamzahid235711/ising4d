import Ising4D.formal.AGLimit
import Ising4D.formal.CutMix
import Ising4D.formal.MomentDrift
import Mathlib.Order.PiLex

/-!
# A free-volume limit for the tested disconnection

The ambient finite set increases before any temperature or spatial
limit. A terminal missing from the finite set contributes zero even
when labels coincide. The weight is always the reciprocal full
susceptibility. The finite current terms use the same lexicographic
order as the site charges. Their limit is identified with the actual
spin polynomial J and its direction-averaged endpoint test.
-/

namespace IsingLattice.FreeEndpoint

noncomputable section

open Filter Finset IsingCurrent
open scoped Topology

/-- Only the site order used in the finite charge decomposition changes.
The finite graph and its equality test stay unchanged. -/
abbrev lexOrder (S : Finset Site) : LinearOrder S :=
  let o := LinearOrder.lift' (fun x : S => toLex x.val)
    (show Function.Injective (fun x : S => toLex x.val) from
      fun _ _ h => Subtype.ext (toLex.injective h))
  { toPartialOrder := o.toPartialOrder
    le_total := o.le_total
    toDecidableLE := o.toDecidableLE
    toDecidableLT := o.toDecidableLT
    toDecidableEq := inferInstance
    toOrd := ⟨fun x y => @compareOfLessAndEq S x y o.toLT (o.toDecidableLT x y) inferInstance⟩
    compare_eq_compareOfLessAndEq := by intros; rfl }

attribute [scoped instance] lexOrder

theorem lexOrder_lt (S : Finset Site) (x y : S) :
    @LT.lt S (lexOrder S).toLT x y ↔
      ∃ i, (∀ j, j < i → x.val j = y.val j) ∧ x.val i < y.val i := Iff.rfl

def restrictedProduct (β : ℝ) (a b : Site) (S : Finset Site) (p : Site × Site) : ℝ :=
  if a ∈ S ∧ p.1 ∈ S ∧ b ∈ S ∧ p.2 ∈ S then
    finiteCorr S β (pair a p.1) * finiteCorr S β (pair b p.2)
  else 0

def weighted (β : ℝ) (K : Site × Site → ℝ) (f : Site → ℝ) : ℝ :=
  (chi β)⁻¹ ^ 2 * ∑' p : Site × Site, f (p.1 - p.2) * K p

def finiteApart (β : ℝ) (S : Finset Site) (a b : Site) (f : Site → ℝ) : ℝ :=
  weighted β (AG.restrictedJ β a b S) f

def finiteTotal (β : ℝ) (S : Finset Site) (a b : Site) (f : Site → ℝ) : ℝ :=
  weighted β (restrictedProduct β a b S) f

def limitApart (β : ℝ) (e : Site) (f : Site → ℝ) : ℝ :=
  IsingLattice.Endpoint.testMass (J β) f e / (chi β)^2

def limitTotal (β : ℝ) (e : Site) (f : Site → ℝ) : ℝ :=
  IsingLattice.Endpoint.testMass (IsingLattice.Endpoint.majorant (G β)) f e / (chi β)^2

variable {β : ℝ}

private theorem weighted_in (β : ℝ) (S : Finset Site) (K : Site × Site → ℝ)
    (h : ∀ p, p ∉ S ×ˢ S → K p = 0) (f : Site → ℝ) :
    weighted β K f = ∑ x : S, ∑ y : S, (chi β)⁻¹ ^ 2 * K (x.val,y.val) *
      f (x.val - y.val) := by
  have hs (p : Site × Site) (hp : p ∉ S ×ˢ S) : f (p.1-p.2) * K p = 0 := by
    rw [h p hp,mul_zero]
  rw [weighted,tsum_eq_sum hs,sum_product,← sum_coe_sort,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  dsimp
  ring

theorem finiteApart_in (hβ : 0 ≤ β) (S : Finset Site) (a b : S) (f : Site → ℝ) :
    finiteApart β S a b f =
      IsingCurrent.Endpoint.apart (spinGraph S) (fun _ => β) (embedSites S)
        (chi β)⁻¹ a b f := by
  have hz (p : Site × Site) (hp : p ∉ S ×ˢ S) : AG.restrictedJ β a b S p = 0 :=
    if_neg fun h => hp (mem_product.mpr ⟨h.2.1,h.2.2.2⟩)
  rw [finiteApart,weighted_in β S _ hz]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [AG.restrictedJ,if_pos ⟨a.property,x.property,b.property,y.property⟩,finiteJ_eq S hβ a x b y]
  rfl

theorem finiteTotal_in (S : Finset Site) (a b : S) (f : Site → ℝ) :
    finiteTotal β S a b f =
      IsingCurrent.Endpoint.total (spinGraph S) (fun _ => β) (embedSites S)
        (chi β)⁻¹ a b f := by
  have hz (p : Site × Site) (hp : p ∉ S ×ˢ S) : restrictedProduct β a b S p = 0 :=
    if_neg fun h => hp (mem_product.mpr ⟨h.2.1,h.2.2.2⟩)
  rw [finiteTotal,weighted_in β S _ hz]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [restrictedProduct,if_pos ⟨a.property,x.property,b.property,y.property⟩,
    finiteCorr_embed_pair S β a x,finiteCorr_embed_pair S β b y]
  rfl

theorem restrictedProduct_bound (hβ : 0 ≤ β) (a b : Site) (S : Finset Site) (p : Site × Site) :
    ‖restrictedProduct β a b S p‖ ≤ G β (p.1-a) * G β (p.2-b) := by
  rw [Real.norm_eq_abs]
  unfold restrictedProduct
  split
  · rw [abs_of_nonneg (mul_nonneg (finiteCorr_nonneg S hβ _) (finiteCorr_nonneg S hβ _))]
    exact mul_le_mul (finiteCorr_pair_le S hβ le_rfl _ _) (finiteCorr_pair_le S hβ le_rfl _ _)
      (finiteCorr_nonneg S hβ _) (G_nonneg hβ _)
  · rw [abs_zero]
    exact mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _)

theorem restrictedProduct_tendsto (hβ : 0 ≤ β) (a b : Site) (p : Site × Site) :
    Tendsto (fun S => restrictedProduct β a b S p) atTop
      (𝓝 (G β (p.1-a) * G β (p.2-b))) := by
  rw [← freeCorr_pair hβ,← freeCorr_pair hβ]
  apply ((finiteCorr_tendsto hβ _).mul (finiteCorr_tendsto hβ _)).congr'
  filter_upwards [eventually_site a,eventually_site p.1,eventually_site b,eventually_site p.2]
    with S ha hx hb hy
  exact (if_pos ⟨ha,hx,hb,hy⟩).symm


open IsingLattice.Endpoint

private theorem weighted_tendsto (hβ : 0 ≤ β) (a b : Site) (f : Site → ℝ)
    (hf : Summable (tested (majorant (G β)) f (b-a))) (H : Kernel)
    (ht : ∀ x y, H a x b y = H 0 (x-a) (b-a) (y-a))
    (K : Finset Site → Site × Site → ℝ)
    (hk : ∀ S p, ‖K S p‖ ≤ G β (p.1-a) * G β (p.2-b))
    (hc : ∀ p, Tendsto (fun S => K S p) atTop (𝓝 (H a p.1 b p.2))) :
    Tendsto (fun S => weighted β (K S) f) atTop
      (𝓝 (testMass H f (b-a) / (chi β)^2)) := by
  let e := Equiv.prodCongr (Equiv.subRight a) (Equiv.subRight a)
  let U := (tested (majorant (G β)) f (b-a)) ∘ e
  have hu (p : Site × Site) : U p = f (p.1-p.2) * (G β (p.1-a) * G β (p.2-b)) := by
    change f ((p.1-a)-(p.2-a)) * (G β (p.1-a-0) * G β ((p.2-a)-(b-a))) = _
    rw [sub_zero,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  have hs : Summable (fun p => ‖U p‖) := summable_real_norm (e.summable_iff.mpr hf)
  have hsum : Tendsto (fun S => ∑' p, f (p.1-p.2) * K S p) atTop
      (𝓝 (∑' p : Site × Site, f (p.1-p.2) * H a p.1 b p.2)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun S p => f (p.1-p.2) * K S p) hs
      (fun p => (hc p).const_mul (f (p.1-p.2))) (Eventually.of_forall fun S p => ?_)
    rw [hu,norm_mul,norm_mul,Real.norm_eq_abs (G β _ * G β _),
      abs_of_nonneg (mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _))]
    exact mul_le_mul_of_nonneg_left (hk S p) (norm_nonneg _)
  have he : (∑' p : Site × Site, f (p.1-p.2) * H a p.1 b p.2) = testMass H f (b-a) := by
    rw [testMass,← e.tsum_eq (tested H f (b-a))]
    refine tsum_congr fun ⟨x,y⟩ => ?_
    change f (x-y) * H a x b y = f ((x-a)-(y-a)) * H 0 (x-a) (b-a) (y-a)
    rw [ht,sub_sub_sub_cancel_right]
  rw [he] at hsum
  rw [div_eq_mul_inv,mul_comm,← inv_pow]
  exact hsum.const_mul ((chi β)⁻¹ ^ 2)

theorem finiteApart_tendsto (hβ : 0 ≤ β) (a b : Site) (f : Site → ℝ)
    (hf : Summable (tested (majorant (G β)) f (b-a))) :
    Tendsto (fun S => finiteApart β S a b f) atTop (𝓝 (limitApart β (b-a) f)) :=
  weighted_tendsto hβ a b f hf (J β) (fun x y => J_recenter hβ a x b y)
    (AG.restrictedJ β a b) (AG.restrictedJ_bound hβ a b) (AG.restrictedJ_tendsto hβ a b)

theorem finiteTotal_tendsto (hβ : 0 ≤ β) (a b : Site) (f : Site → ℝ)
    (hf : Summable (tested (majorant (G β)) f (b-a))) :
    Tendsto (fun S => finiteTotal β S a b f) atTop (𝓝 (limitTotal β (b-a) f)) :=
  weighted_tendsto hβ a b f hf (majorant (G β))
    (fun x y => majorant_translate (G β) a x b y)
    (restrictedProduct β a b) (restrictedProduct_bound hβ a b) (restrictedProduct_tendsto hβ a b)

theorem limitTotal_one (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) :
    limitTotal β e (fun _ => 1) = 1 := by
  rw [limitTotal,majorant_mass (G_nonneg hβ) hs]
  exact div_self (sq_pos_of_pos (chi_pos hβ hs)).ne'

theorem limitApart_one (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) (he : l1 e = 1) :
    limitApart β e (fun _ => 1) = q β := (q_fixed hβ hs e he).symm

/-- The law G/χ is the reference displaced terminal on the group. -/
def spinLaw (β : ℝ) (v : Site) : ℝ := G β v / chi β

theorem spinLaw_mass (hβ : 0 ≤ β) (hs : Summable (G β)) : HasSum (spinLaw β) 1 := by
  have h := hs.hasSum.div_const (chi β)
  rw [show (∑' v, G β v) = chi β from rfl,div_self (chi_pos hβ hs).ne'] at h
  exact h

theorem spinLaw_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (v : Site) :
    0 ≤ spinLaw β v := div_nonneg (G_nonneg hβ v) (chi_pos hβ hs).le

theorem leg_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) (u v : S) :
    (chi β)⁻¹ * correlation (spinGraph S) (fun _ => β) (pair u v) ≤
      spinLaw β (embedSites S v - embedSites S u) := by
  rw [← finiteCorr_embed_pair,spinLaw,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (finiteCorr_pair_le S hβ le_rfl _ _) (chi_pos hβ hs).le

theorem row_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) (u : S) :
    Detector.row (spinGraph S) (fun _ => β) (chi β)⁻¹ u ≤ 1 :=
  Detector.row_le_one _ _ _ (embedSites S) (spinLaw_mass hβ hs)
    (spinLaw_nonneg hβ hs) (leg_bound hβ hs S) u

theorem full_mass_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) (u v : S) :
    IsingCurrent.Endpoint.total (spinGraph S) (fun _ => β) (embedSites S)
      (chi β)⁻¹ u v (fun _ => 1) ≤ 1 :=
  IsingCurrent.Endpoint.total_one_le _ _ (embedSites S) u v (fun _ => hβ)
    (inv_nonneg.mpr (chi_pos hβ hs).le) (spinLaw_mass hβ hs)
    (spinLaw_nonneg hβ hs) (leg_bound hβ hs S)


theorem avg_apart (β : ℝ) (f : Site → ℝ) :
    directions (fun e => limitApart β e f) / 8 = endpointAvg β f := by
  simp only [limitApart,endpointAvg,directions,div_eq_mul_inv,← add_mul,← sum_mul]
  ring

theorem avg_total (β : ℝ) (f : Site → ℝ) :
    directions (fun e => limitTotal β e f) / 8 = unrestrictedEndpoint β f := by
  simp only [limitTotal,unrestrictedEndpoint,directions,div_eq_mul_inv,← add_mul,← sum_mul]
  ring

theorem finiteApart_average (hβ : 0 ≤ β) (f : Site → ℝ)
    (hf : ∀ e, Summable (tested (majorant (G β)) f e)) :
    Tendsto (fun S => directions (fun e => finiteApart β S 0 e f) / 8) atTop
      (𝓝 (endpointAvg β f)) := by
  rw [← avg_apart]
  have h (e : Site) : Tendsto (fun S => finiteApart β S 0 e f) atTop (𝓝 (limitApart β e f)) := by
    simpa only [sub_zero] using finiteApart_tendsto hβ 0 e f (hf _)
  exact (tendsto_finset_sum _ (fun i _ => (h (step i)).add (h (-step i)))).div_const 8

theorem finiteTotal_average (hβ : 0 ≤ β) (f : Site → ℝ)
    (hf : ∀ e, Summable (tested (majorant (G β)) f e)) :
    Tendsto (fun S => directions (fun e => finiteTotal β S 0 e f) / 8) atTop
      (𝓝 (unrestrictedEndpoint β f)) := by
  rw [← avg_total]
  have h (e : Site) : Tendsto (fun S => finiteTotal β S 0 e f) atTop (𝓝 (limitTotal β e f)) := by
    simpa only [sub_zero] using finiteTotal_tendsto hβ 0 e f (hf _)
  exact (tendsto_finset_sum _ (fun i _ => (h (step i)).add (h (-step i)))).div_const 8

def finiteCov (β : ℝ) (S : Finset Site) (a b : Site) (f : Site → ℝ) : ℝ :=
  finiteTotal β S a b (fun _ => 1) * finiteApart β S a b f -
    finiteApart β S a b (fun _ => 1) * finiteTotal β S a b f

theorem finiteCov_in (hβ : 0 ≤ β) (S : Finset Site) (a b : S) (f : Site → ℝ) :
    finiteCov β S a b f =
      Detector.cov (spinGraph S) (fun _ => β) (embedSites S) (chi β)⁻¹ a b
        (Detector.FarApart (spinGraph S) a b) f := by
  rw [finiteCov,Detector.cov_apart,finiteTotal_in S a b,finiteTotal_in S a b,
    finiteApart_in hβ S a b,finiteApart_in hβ S a b]

theorem finiteCov_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) (f : Site → ℝ)
    (hf : Summable (tested (majorant (G β)) f (b-a))) :
    Tendsto (fun S => finiteCov β S a b f) atTop
      (𝓝 (limitApart β (b-a) f - limitApart β (b-a) (fun _ => 1) * limitTotal β (b-a) f)) := by
  have h₁ := majorant_one (G_nonneg hβ) hs (b-a)
  have ht := ((finiteTotal_tendsto hβ a b _ h₁).mul (finiteApart_tendsto hβ a b f hf)).sub
    ((finiteApart_tendsto hβ a b _ h₁).mul (finiteTotal_tendsto hβ a b f hf))
  rw [limitTotal_one hβ hs,one_mul] at ht
  exact ht

/-- An additive finite-boundary error may be removed before taking
the temperature limit. All four tested sums converge separately. -/
theorem wave_limit (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) (he : l1 e = 1)
    (f : Site → ℝ) (hf : Summable (tested (majorant (G β)) f e))
    {δ : ℝ} {err : Finset Site → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ S : Finset Site in atTop, |finiteCov β S 0 e f| ≤
      finiteApart β S 0 e (fun _ => 1) * δ + err S) :
    |limitApart β e f - q β * limitTotal β e f| ≤ q β * δ := by
  have ht := finiteCov_tendsto hβ hs 0 e f (by simpa only [sub_zero] using hf)
  have hu := finiteApart_tendsto hβ 0 e _ (majorant_one (G_nonneg hβ) hs _)
  rw [sub_zero,limitApart_one hβ hs e he] at ht hu
  simpa only [add_zero] using le_of_tendsto_of_tendsto ht.abs ((hu.mul_const δ).add herr) h

private theorem direction_bound (H : Site → ℝ) (c : ℝ)
    (h : ∀ e, l1 e = 1 → |H e| ≤ c) : |directions H| ≤ 8*c := by
  calc
    _ ≤ ∑ _ : Fin 4, (c+c) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      exact (abs_add_le _ _).trans (add_le_add (h _ (l1_step i))
        (h _ ((l1_one _).mpr ⟨i,Or.inr rfl⟩)))
    _ = _ := by simp; ring

/-- Averaging preserves the constant because the infinite-volume
disconnection mass is the same in all eight directions. -/
theorem conditioned_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (f : Site → ℝ) {δ : ℝ}
    (h : ∀ e, l1 e = 1 → |limitApart β e f - q β * limitTotal β e f| ≤ q β * δ) :
    |conditionedEndpoint β f - unrestrictedEndpoint β f| ≤ δ := by
  have hq := q_pos hβ hs
  have hsum := direction_bound _ _ h
  have he : directions (fun e => limitApart β e f - q β * limitTotal β e f) =
      8 * (endpointAvg β f - q β * unrestrictedEndpoint β f) := by
    rw [← avg_apart,← avg_total]
    have hd : directions (fun e => limitApart β e f - q β * limitTotal β e f) =
        directions (fun e => limitApart β e f) -
          q β * directions (fun e => limitTotal β e f) := by
      unfold directions
      rw [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hd]
    ring
  rw [he,abs_mul,abs_of_pos (show (0:ℝ)<8 by norm_num)] at hsum
  have hfinal := le_of_mul_le_mul_left hsum (show (0:ℝ)<8 by norm_num)
  have heq : conditionedEndpoint β f - unrestrictedEndpoint β f =
      (endpointAvg β f - q β * unrestrictedEndpoint β f) / q β := by
    unfold conditionedEndpoint
    field_simp
  rw [heq,abs_div,abs_of_pos hq]
  exact (div_le_iff₀ hq).mpr (hfinal.trans_eq (mul_comm _ _))

/-- In particular a bound on actual finite current sums, with a boundary
error vanishing along the free net, gives the normalised endpoint estimate.
No lower bound uniform in β on q is needed for this step. -/
theorem conditioned_from_current (hβ : 0 ≤ β) (hs : Summable (G β)) (f : Site → ℝ)
    (hf : ∀ e, Summable (tested (majorant (G β)) f e)) {δ : ℝ}
    (err : Site → Finset Site → ℝ) (herr : ∀ e, l1 e = 1 → Tendsto (err e) atTop (𝓝 0))
    (h : ∀ e, l1 e = 1 → ∀ᶠ S : Finset Site in atTop, ∀ a b : S, a.val = 0 → b.val = e →
      |Detector.cov (spinGraph S) (fun _ => β) (embedSites S) (chi β)⁻¹ a b
        (Detector.FarApart (spinGraph S) a b) f| ≤
       IsingCurrent.Endpoint.apart (spinGraph S) (fun _ => β) (embedSites S) (chi β)⁻¹ a b
           (fun _ => 1) * δ + err e S) :
    |conditionedEndpoint β f - unrestrictedEndpoint β f| ≤ δ := by
  apply conditioned_bound hβ hs f
  intro e he
  refine wave_limit hβ hs e he f (hf e) (herr e he) ?_
  filter_upwards [h e he,eventually_site 0,eventually_site e] with S hS ha hb
  rw [finiteCov_in hβ S ⟨0,ha⟩ ⟨e,hb⟩,finiteApart_in hβ S ⟨0,ha⟩ ⟨e,hb⟩]
  exact hS _ _ rfl rfl

end

end IsingLattice.FreeEndpoint
