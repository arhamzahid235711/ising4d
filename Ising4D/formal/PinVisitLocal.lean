import Ising4D.formal.PinVisitRate

/-!
# Inverse under the full pinned generating law

Fix both temperatures and a finite mark range before taking the
free-volume limit. The tested law retains the probability of visiting v.
When v−a has an inadequate weight, only its own switched term loses
the inverse factor. The independent star term still gains 1/B(t).
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

open IsingCurrent CurrentSwitch Finset Price Ordered

theorem window_pin_pair {β η ε : ℝ} {m M : ℕ}
    (h : PinFamily β m M ε η) (V W : Finset Site) :
    ∀ᶠ S : Finset Site in atTop, ∀ v ∈ V, ∀ a ∈ W,
      M ≤ maxRadius (a-v) → adequate β η (a-v) → PinAt S β v a m M ε := by
  refine (eventually_all_finset V).mpr fun v _ =>
    (eventually_all_finset W).mpr fun a _ => ?_
  by_cases ha : M ≤ maxRadius (a-v) ∧ adequate β η (a-v)
  · exact (h v a ha.1 ha.2).mono fun _ h₁ _ _ => h₁
  · exact Eventually.of_forall fun _ hd hq => False.elim (ha ⟨hd,hq⟩)

private theorem scale_visit {U p q X e B : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hX : X ≤ U/B) (he : e ≤ 1/B) (b : Prop) :
    p * (X+e + if b then q*(X+2*e) else q) + p*(1/B) ≤
      p * ((U+2)/B + if b then q*((U+2)/B) else q) := by
  rw [← mul_add,add_div]
  apply mul_le_mul_of_nonneg_left _ hp
  have h₁ : X+e+1/B ≤ U/B+2/B := by linarith only [hX,he,show 2/B = 2*(1/B) by ring]
  have h₂ : X+2*e ≤ U/B+2/B := by linarith only [hX,he,show 2/B = 2*(1/B) by ring]
  rw [add_right_comm (X+e)]
  exact add_le_add h₁ (by split <;> [exact mul_le_mul_of_nonneg_left h₂ hq; exact le_rfl])

theorem pinVisit_local_range :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ F : Finset Site, ∀ N : ℕ,
      ∀ᶠ S : Finset Site in atTop, ∀ z a v : S, z.val = 0 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val →
      v.val ∈ F → radius 385 t ≤ maxRadius v.val →
      adequate (betaC-s) (pinSlack t) v.val → pinWidth t ≤ maxRadius (v.val-a.val) →
      pinReciprocal (betaC-s) z a v (pinRadius t) ≤
        G (betaC-s) v.val * (K/B t +
          if eligible (betaC-s) (pinSlack t) (pinWidth t) N (v.val-a.val) then
            G (betaC-s) (v.val-a.val)/G (betaC-s) a.val * (K/B t)
          else G (betaC-s) (v.val-a.val)/G (betaC-s) a.val) := by
  obtain ⟨U,hU,hI⟩ := pin_inverse
  refine ⟨U+2,by positivity,?_⟩
  filter_upwards [pin_factor,pin_mesh,pin_visit_scale,price_time,price_region,hI,
    pin_window 410 420 (by norm_num) (by norm_num)] with t hf he h ht hr hi hw s hs F N
  let W := box (farRadius s)
  have hu := ht s hs
  have hc := (hr s hs).cut
  obtain ⟨hβ,hβ',hg⟩ := hc.subcritical
  have hξ := threshold_pos hc.pos
  have hη : 0 < pinSlack t := by have := hu.valid.pos; unfold pinSlack; positivity
  filter_upwards [window_pin_pair (hw s hs) F W,hi s hs F] with S hS hV z a v hz ha hv hd hv' hq
  have h₁ := h.cut.trans hd
  have h₂ := hS v.val hv z.val (by rw [hz]; exact zero_mem_box _)
    (by rw [maxRadius_symm,hz,sub_zero]; exact h.point.trans h₁)
    ((adequate_turn (a:=z.val) hβ v.val).mp (by simpa only [hz,sub_zero]))
  have h₃ := hS v.val hv a.val (mem_sdiff.mp ha.1).1 (by
    rw [maxRadius_symm]; exact h.point.trans hq)
  have h₄ := pinVisit_bound (R:=pinWidth t) (N:=N) hβ hg he.1.le hη h.test z a v hz hv' h₂
    (fun hq' => h₃ ((adequate_turn (a:=a.val) hβ v.val).mp hq'.2))
  have h₅ := pin_noise_bound hβ hβ' hg h.ready h.room z a v hz hξ hη ha.2 hv' h₁ hq
  have hp := G_nonneg hβ v.val
  refine h₄.trans ((add_le_add le_rfl
    (h₅.trans (mul_le_mul_of_nonneg_left (hf s hs) hp))).trans ?_)
  exact scale_visit hp (div_nonneg (G_nonneg hβ _) (G_nonneg hβ _)) (hV v hv) he.2 _

theorem pinVisit_local :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ᶠ S : Finset Site in atTop, ∀ z a v : S, z.val = 0 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val →
      eligible (betaC-s) (1/T t^80) (radius 385 t) ((farRadius s)^2) v.val →
      v.val-a.val ∉ box (radius 405 t) →
      let β := betaC-s
      let m := rounded (T t/20)
      integral (pinVisit β z a) (fun P =>
        if v ∈ P then singleInverse (markRef S β v m) (P ∩ hitRegion S v.val m) else 0) ≤
        G β v.val * (K/B t +
          if eligible β (1/T t^80) (radius 405 t) ((farRadius s)^2) (v.val-a.val) then
            G β (v.val-a.val)/G β a.val * (K/B t)
          else G β (v.val-a.val)/G β a.val) := by
  obtain ⟨K,hK,h⟩ := pinVisit_local_range
  refine ⟨K,hK,h.mono fun t ht s hs => ?_⟩
  filter_upwards [ht s hs (box ((farRadius s)^2)) ((farRadius s)^2)]
    with S hS z a v hz ha hv hq
  have he := mem_sdiff.mp hv.1
  exact hS z a v hz ha he.1 (lt_of_not_ge (fun h => he.2 (maxRadius_le.mp h))).le
    hv.2 (lt_of_not_ge (fun h => hq (maxRadius_le.mp h))).le

end
end IsingLattice.Thermal.Physical
