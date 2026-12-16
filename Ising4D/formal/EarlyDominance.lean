import Ising4D.formal.FourierMatch

/-!
# A one-sided comparison from the first observation alone

All weights here keep the full-lattice normalization. Relaxing
disconnection to its early test gives a multiplicative comparison
with only a quadratic additive error. This supplies the cosine input
to the Fourier comparison without any additional marked tests.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Finset Endpoint Thermal FreeEndpoint
open scoped Topology

def EarlyComparison (β ε : ℝ) : Prop :=
  ∀ f : Site → ℝ, (∀ v, 0 ≤ f v) → (∀ v, f v ≤ 1) →
    conditionedEndpoint β f ≤ (1+ε/2) * unrestrictedEndpoint β f + ε^2/16

def EarlyEstimate (K : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ K * T t ^ (-(99:ℝ)/100) ∧
    EarlyComparison (betaC-t) ε

variable {β I ε K : ℝ} {f : Site → ℝ}

theorem comparison_of_first (hβ : 0 ≤ β) (hs : Summable (G β))
    (hir : InfraredMajorant β I) {δ : ℝ} (W : Windows) (hn : 1 ≤ W.n)
    (hm : 64*δ ≤ (q β/2)*ε^2) (hnr : nearCost β I W.N₁ ≤ δ)
    (hp : ∀ e, l1 e = 1 → qR β e W.s ≤ (1+ε/2) * q β)
    (hprod : ∀ x, maxRadius x ≤ W.n → ProductsAt β δ W x) :
    EarlyComparison β ε := by
  have hp' (e) (he : l1 e = 1) : qR β e W.n ≤ (1+ε/2) * q β :=
    (qR_antitone hβ hs e W.sn).trans (hp e he)
  have hpr (e) (he : l1 e = 1) : ProductAt β e W.n W.N₁ δ := by
    filter_upwards [hprod 0 (by simp),hprod e ((maxRadius_le_l1 e).trans (he.le.trans hn))]
      with S h0 he' a b ha hb
    exact ⟨a,(h0 a a ha ha).first,(he' b a hb ha).first⟩
  intro g h0 h1
  refine (conditioned_early hβ hs hir W.n W.N₁ (hn.trans W.n₁) hp' hpr g h0 h1).trans
    (add_le_add le_rfl ?_)
  rw [div_le_iff₀ (q_pos hβ hs)]
  linarith only [hm,hnr]

theorem early_of_cuts (i : Fin 4) (h : PowerCuts i I K) : EarlyEstimate |K| := by
  have ht : Tendsto (fun t => |K| * T t ^ (-(99:ℝ)/100)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,neg_div] using
      (rpow_tendsto_zero (by norm_num : (0:ℝ) < 99/100)).const_mul |K|
  filter_upwards [h,eventual_logSize_lower ordered_nonempty,ht.eventually_lt_const zero_lt_one]
    with t hx he hsmall
  obtain ⟨ε,W,_,δ,_,_,_,_,_,hir,hc,hε,hn,_,_,_,hp,_,hq,_⟩ := hx
  have hT := zero_lt_one.trans_le he.2.2.1
  have hβ := (sub_pos.mpr he.2.1).le
  have hs := summable_of_lt_betaC hβ (sub_lt_self _ he.1)
  have hk := hε.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  exact ⟨ε,hc.pos,hk.trans hsmall.le,hk,
    comparison_of_first hβ hs hir W hn hc.compare hc.near hq hp⟩

theorem unrestricted_one (hβ : 0 ≤ β) (hs : Summable (G β)) :
    unrestrictedEndpoint β (fun _ => 1) = 1 := by
  rw [unrestrictedEndpoint,majorant_total (G_nonneg hβ) hs]
  exact div_self (endpoint_den_pos hβ hs).ne'

theorem unrestricted_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : ∀ v, 0 ≤ f v) :
    0 ≤ unrestrictedEndpoint β f := by
  have he (e) : 0 ≤ testMass (majorant (G β)) f e :=
    tsum_nonneg fun _ => mul_nonneg (hf _) (majorant_nonneg (G_nonneg hβ) _ _ _ _)
  exact div_nonneg (sum_nonneg fun _ _ => add_nonneg (he _) (he _)) (endpoint_den_pos hβ hs).le

theorem unrestricted_complement (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : ∀ v, |f v| ≤ 1) :
    unrestrictedEndpoint β (fun v => 1-f v) = 1 - unrestrictedEndpoint β f := by
  change avg β (majorant (G β)) (fun v => 1-f v) = _
  rw [avg_sub _ _ (fun _ => 1) f (majorant_one (G_nonneg hβ) hs)
    (majorant_bounded (G_nonneg hβ) hs hf)]
  exact congrArg (· - unrestrictedEndpoint β f) (unrestricted_one hβ hs)

theorem conditioned_complement (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : ∀ v, |f v| ≤ 1) :
    conditionedEndpoint β (fun v => 1-f v) = 1 - conditionedEndpoint β f := by
  change avg β (J β) (fun v => 1-f v) / q β = _
  rw [avg_sub _ _ (fun _ => 1) f (J_one_summable hβ hs) (J_tested_summable hβ hs hf),sub_div]
  exact congrArg (· - conditionedEndpoint β f) (conditionedEndpoint_one hβ hs)

theorem unrestricted_unit (hβ : 0 ≤ β) (hs : Summable (G β)) (h0 : ∀ v, 0 ≤ f v)
    (h1 : ∀ v, f v ≤ 1) : unrestrictedEndpoint β f ≤ 1 := by
  have hu := unrestricted_nonneg hβ hs (f := fun v => 1-f v) (fun v => sub_nonneg.mpr (h1 v))
  rw [unrestricted_complement hβ hs (fun v => (abs_of_nonneg (h0 v)).trans_le (h1 v))] at hu
  exact sub_nonneg.mp hu

theorem EarlyComparison.unit_upper (h : EarlyComparison β ε) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (h0 : ∀ v, 0 ≤ f v)
    (h1 : ∀ v, f v ≤ 1) :
    conditionedEndpoint β f - unrestrictedEndpoint β f ≤ ε := by
  have ha := mul_le_of_le_one_right hε (unrestricted_unit hβ hs h0 h1)
  have hb := mul_le_of_le_one_right hε hε'
  linarith only [h f h0 h1,ha,hb,hε]

theorem EarlyComparison.unit_gap (h : EarlyComparison β ε) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (h0 : ∀ v, 0 ≤ f v)
    (h1 : ∀ v, f v ≤ 1) :
    |conditionedEndpoint β f - unrestrictedEndpoint β f| ≤ ε := by
  have hf (v) : |f v| ≤ 1 := (abs_of_nonneg (h0 v)).trans_le (h1 v)
  have hh := h.unit_upper hβ hs hε hε' (f := fun v => 1-f v)
    (fun v => sub_nonneg.mpr (h1 v)) (fun v => sub_le_self _ (h0 v))
  rw [conditioned_complement hβ hs hf,unrestricted_complement hβ hs hf] at hh
  exact abs_le.mpr ⟨by linarith only [hh],h.unit_upper hβ hs hε hε' h0 h1⟩

theorem EarlyComparison.signed_gap (h : EarlyComparison β ε) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hf : ∀ v, |f v| ≤ 1) :
    |conditionedEndpoint β f - unrestrictedEndpoint β f| ≤ 2*ε := by
  let g := fun v => (1:ℝ)/2 * (1-f v)
  have h0 (v) : 0 ≤ g v := by unfold g; linarith only [abs_le.mp (hf v)]
  have h1 (v) : g v ≤ 1 := by unfold g; linarith only [abs_le.mp (hf v)]
  have hc : conditionedEndpoint β g = 1/2 * (1-conditionedEndpoint β f) := by
    rw [←conditioned_complement hβ hs hf]
    change avg β (J β) (fun v => (1:ℝ)/2 * (1-f v)) / _ = _
    rw [avg_scale _ _ (fun v => 1-f v),mul_div_assoc]
    rfl
  have hu : unrestrictedEndpoint β g = 1/2 * (1-unrestrictedEndpoint β f) := by
    rw [←unrestricted_complement hβ hs hf]
    exact avg_scale β (majorant (G β)) (fun v => 1-f v) _
  have hg := h.unit_gap hβ hs hε hε' h0 h1
  rw [hc,hu] at hg
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hg])

theorem EarlyEstimate.cosine (h : EarlyEstimate K) (hK : 0 ≤ K) :
    CosineEstimate (2*K) := by
  filter_upwards [h,eventual_logSize_lower ordered_nonempty] with t he ht k _
  obtain ⟨ε,hε,hε',hk,hc⟩ := he
  have hb := (sub_pos.mpr ht.2.1).le
  have hs := summable_of_lt_betaC hb (sub_lt_self _ ht.1)
  refine (hc.signed_gap hb hs hε.le hε' (wave_bound k)).trans ?_
  have hu := Real.rpow_le_rpow_of_exponent_le ht.2.2.1
    (by norm_num : -(99:ℝ)/100 ≤ -(7/8))
  rw [Real.rpow_neg (zero_le_one.trans ht.2.2.1)] at hu
  rw [div_eq_mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left hu hK)) (by norm_num)

end
end IsingLattice.Spectral
