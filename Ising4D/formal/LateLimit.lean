import Ising4D.formal.WindowMix
import Ising4D.formal.CommonShift

/-!
# Transmitting one bounded endpoint test in free volume

All radii and roots are fixed before letting the free volume increase.
Only the early survival and two numbers at the separated pair are
compared in the limit. The single-current comparisons, detours and
mark bounds have their own independent hypotheses.
-/

namespace IsingLattice.FreeEndpoint

noncomputable section

open Filter IsingLattice.Endpoint
open scoped Topology

variable {β B I ε δ t : ℝ} {W : Windows}

theorem qR_ge (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) (he : l1 e = 1) (s : ℕ) :
    q β ≤ qR β e s :=
  le_of_tendsto (qR_tendsto hβ hs e he) ((eventually_ge_atTop s).mono fun _ hu =>
    qR_antitone hβ hs e hu)

/-- The floor and relative early loss hold simultaneously in all
sufficiently large ambient volumes. No finite direction symmetry is used. -/
theorem near_eventually (hβ : 0 ≤ β) (hs : Summable (G β)) (hε : 0 < ε)
    (e : Site) (he : l1 e = 1) (s : ℕ) (hp : qR β e s ≤ (1+ε/2) * q β) :
    ∀ᶠ S : Finset Site in atTop, q β/2 ≤ finiteLocalQ β e (box s) S ∧
      finiteLocalQ β e (box s) S - finiteApart β S 0 e (fun _ => 1) ≤
        finiteLocalQ β e (box s) S * ε := by
  have hq := q_pos hβ hs
  have hr := qR_ge hβ hs e he s
  have h₁ : q β/2 < qR β e s := by linarith
  have h₂ : qR β e s - q β - qR β e s * ε < 0 := by
    linarith only [hp,mul_le_mul_of_nonneg_right hr hε.le,mul_pos hq hε]
  have hvol : Tendsto (finiteLocalQ β e (box s)) atTop (𝓝 (qR β e s)) :=
    finiteLocalQ_tendsto hβ hs e (box s)
  have hap := finiteApart_tendsto hβ 0 e _ (majorant_one (G_nonneg hβ) hs _)
  rw [sub_zero,limitApart_one hβ hs e he] at hap
  filter_upwards [hvol.eventually (lt_mem_nhds h₁),
    ((hvol.sub hap).sub (hvol.mul_const ε)).eventually (gt_mem_nhds h₂)] with S h₁' h₂'
  exact ⟨le_of_lt h₁',sub_nonpos.mp (le_of_lt h₂')⟩

theorem far_eventually (hβ : 0 ≤ β) (hs : Summable (G β)) (hε : 0 < ε)
    (c d : Site) (f : Site → ℝ) (hf : ∀ v, |f v| ≤ 1)
    (hfar : 1 - limitApart β (d-c) (fun _ => 1) ≤ ε/4)
    (hv : |limitApart β (d-c) f - limitApart β (d-c) (fun _ => 1)*limitTotal β (d-c) f| ≤ ε^2/2) :
    ∀ᶠ S : Finset Site in atTop, 1 - finiteApart β S c d (fun _ => 1) ≤ ε/2 ∧
      |finiteCov β S c d f| ≤ ε^2 := by
  have h₁ := (finiteApart_tendsto hβ c d _ (majorant_one (G_nonneg hβ) hs _)).const_sub 1
  have h₂ := (finiteCov_tendsto hβ hs c d f (majorant_bounded (G_nonneg hβ) hs hf _)).abs
  filter_upwards [h₁.eventually (gt_mem_nhds (hfar.trans_lt (show ε/4 < ε/2 by linarith))),
    h₂.eventually (gt_mem_nhds (hv.trans_lt (show ε^2/2 < ε^2 by linarith [sq_pos_of_pos hε])))] with S hu hv'
  exact ⟨le_of_lt hu,le_of_lt hv'⟩

/-- The bound still contains the *early* survival mass. It multiplies
the whole second-order comparison. -/
theorem two_cut_limit (hβ : 0 ≤ β) (hs : Summable (G β)) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hIR : InfraredMajorant β I) (H : Costs β B I ε δ t W)
    (e : Site) (he : l1 e = 1) (c d : Site) (hn : 1 ≤ W.n)
    (hc : maxRadius c ≤ W.n) (hd : maxRadius d ≤ W.n)
    (hprod : ∀ x, maxRadius x ≤ W.n → ProductsAt β δ W x)
    (hpath : ∀ x, maxRadius x ≤ W.n → DetourAt β t W x)
    (hp : qR β e W.s ≤ (1+ε/2) * q β) (f : Site → ℝ) (hf : ∀ v, |f v| ≤ 1)
    (hfar : 1 - limitApart β (d-c) (fun _ => 1) ≤ ε/4)
    (hv : |limitApart β (d-c) f - limitApart β (d-c) (fun _ => 1)*limitTotal β (d-c) f| ≤ ε^2/2) :
    |limitApart β e f - q β * limitTotal β e f| ≤ 18 * qR β e W.s * ε^2 := by
  have hcov := (finiteCov_tendsto hβ hs 0 e f (majorant_bounded (G_nonneg hβ) hs hf _)).abs
  rw [sub_zero,limitApart_one hβ hs e he] at hcov
  have hvol : Tendsto (finiteLocalQ β e (box W.s)) atTop (𝓝 (qR β e W.s)) :=
    finiteLocalQ_tendsto hβ hs e (box W.s)
  apply le_of_tendsto_of_tendsto hcov ((hvol.const_mul 18).mul_const (ε^2))
  have hsingle (x : Site) (hx : maxRadius x ≤ W.n) :=
    single_eventually hβ hs H.mix x hx (hprod x hx) (hpath x hx)
  filter_upwards [near_eventually hβ hs H.pos e he W.s hp,
    far_eventually hβ hs H.pos c d f hf hfar hv,
    hsingle 0 (by simp),hsingle e ((maxRadius_le_l1 e).trans (he.le.trans hn)),
    hsingle c hc,hsingle d hd,eventually_site 0,eventually_site e,eventually_site c,eventually_site d]
    with S hnear hfar' ha hb hc' hd' h0 he' hcs hds
  let a : S := ⟨0,h0⟩
  exact two_cut_volume hβ hs hB hI hIR H (ha a a rfl rfl) (hb ⟨e,he'⟩ a rfl rfl)
    (hc' ⟨c,hcs⟩ a rfl rfl) (hd' ⟨d,hds⟩ a rfl rfl) rfl hnear.1 hnear.2 hfar'.1 f hf hfar'.2

/-- The same four scalar hypotheses now concern the two marked tests,
the integrated mark deficit and the early survival bound. No covariance
estimate is assumed at either pair of roots. -/
theorem conditioned_of_marks (hβ : 0 ≤ β) (hs : Summable (G β)) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hIR : InfraredMajorant β I) (H : Costs β B I ε δ t W) (hε : ε ≤ 1)
    (c d : Site) (hn : 1 ≤ W.n) (hc : maxRadius c ≤ W.n) (hd : maxRadius d ≤ W.n)
    (hprod : ∀ x, maxRadius x ≤ W.n → ProductsAt β δ W x)
    (hpath : ∀ x, maxRadius x ≤ W.n → DetourAt β t W x)
    (hp : ∀ e, l1 e = 1 → qR β e W.s ≤ (1+ε/2) * q β)
    (f : Site → ℝ) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1)
    (hshift : ∀ v, f (v+(d-c)) = f v)
    (hm : MarkedAt β c d f (ε/4) (ε^2/2)) :
    |conditionedEndpoint β f - unrestrictedEndpoint β f| ≤ 27*ε^2 := by
  obtain ⟨hfar,hv⟩ := far_from_marks hβ hs c d f h0 h1 hshift hm
  apply conditioned_bound hβ hs f
  intro e he
  apply (two_cut_limit hβ hs hB hI hIR H e he c d hn hc hd hprod hpath (hp e he)
    f (fun v => (abs_of_nonneg (h0 v)).trans_le (h1 v)) hfar hv).trans
  have hq := q_pos hβ hs
  have hle : 18*qR β e W.s ≤ q β * 27 := by
    linarith only [hp e he,mul_le_of_le_one_left hq.le hε]
  exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ε)).trans_eq (mul_assoc _ _ _)

end
end IsingLattice.FreeEndpoint
