import Ising4D.formal.FreeEndpoint

/-!
# Testing a contact by one function and its complement

Use the real endpoint labels in each lexicographic charge. At a common
mark the predicted main term has the law of the difference of two
independent spin displacements. Two one-sided estimates, for f and 1−f,
and an integrated lower estimate suffice. The lower estimate is applied
after summing both endpoints. For transverse root separation the free
unrestricted reference is exactly the same law on this test.
-/

namespace IsingLattice.FreeEndpoint

noncomputable section

open IsingCurrent IsingCurrent.Endpoint Finset Filter
open scoped Topology

variable {β θ η : ℝ}

/-- Reciprocally weighted displacements on the full group. -/
def ref (β : ℝ) (f : Site → ℝ) : ℝ := reference (spinLaw β) f

theorem ref_mem (hβ : 0 ≤ β) (hs : Summable (G β)) (f : Site → ℝ)
    (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1) : 0 ≤ ref β f ∧ ref β f ≤ 1 := by
  have hπ := spinLaw_nonneg hβ hs
  refine ⟨tsum_nonneg fun p => mul_nonneg (mul_nonneg (hπ _) (hπ _)) (h0 _),?_⟩
  exact (le_abs_self _).trans (reference_bound (spinLaw_mass hβ hs) hπ f fun v =>
    (abs_of_nonneg (h0 v)).trans_le (h1 v))

theorem ref_complement (hβ : 0 ≤ β) (hs : Summable (G β)) (f : Site → ℝ)
    (hf : ∀ v, |f v| ≤ 1) : ref β (fun v => 1-f v) = 1 - ref β f := by
  have h := reference_add_one (spinLaw_mass hβ hs)
    (f := fun v => -f v) (fun v => by simpa using hf v)
  simpa only [sub_eq_add_neg,reference_neg,ref] using h

/-- Recentring each unrestricted label separately requires only the
displayed invariance of the chosen test under this one shift. -/
theorem ref_total (β : ℝ) (e : Site) (f : Site → ℝ) (hf : ∀ v, f (v+e) = f v) :
    limitTotal β e f = ref β f := by
  let t := Equiv.prodCongr (Equiv.refl Site) (Equiv.subRight e)
  rw [limitTotal,IsingLattice.Endpoint.testMass,← tsum_div_const,ref,reference,← t.tsum_eq
    (fun p => spinLaw β p.1 * spinLaw β p.2 * f (p.1-p.2))]
  refine tsum_congr fun ⟨x,y⟩ => ?_
  change f (x-y) * (G β (x-0) * G β (y-e)) / (chi β)^2 =
    spinLaw β x * spinLaw β (y-e) * f (x-(y-e))
  rw [sub_zero,show x-(y-e) = x-y+e by abel,hf,spinLaw,spinLaw,div_eq_mul_inv,
    div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
  ring

/-- A mass restricted to a single mark z. Both actual labels are
summed, with no independence hypothesis inside the test. -/
def atMark (β : ℝ) (S : Finset Site) (c d z : S) (f : Site → ℝ) : ℝ :=
  ∑ x, ∑ y, contact (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z x y * f (x.val-y.val)

def finiteJoin (β : ℝ) (S : Finset Site) (c d : Site) (f : Site → ℝ) : ℝ :=
  finiteTotal β S c d f - finiteApart β S c d f

def limitJoin (β : ℝ) (e : Site) (f : Site → ℝ) : ℝ :=
  limitTotal β e f - limitApart β e f

theorem sum_atMark (hβ : 0 ≤ β) (S : Finset Site) (c d : S) (f : Site → ℝ) :
    ∑ z, atMark β S c d z f = finiteJoin β S c d f := by
  rw [finiteJoin,finiteTotal_in S c d,finiteApart_in hβ S c d,← tested_apart,add_sub_cancel_right,
    ← joint_contact _ _ _ _ _ _ (fun _ => hβ)]
  rfl

theorem atMark_one (β : ℝ) (S : Finset Site) (c d z : S) :
    atMark β S c d z (fun _ => 1) = siteMass (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z := by
  simp only [atMark,mul_one,integrate_contact]

theorem atMark_complement (β : ℝ) (S : Finset Site) (c d z : S) (f : Site → ℝ) :
    atMark β S c d z (fun v => 1-f v) =
      atMark β S c d z (fun _ => 1) - atMark β S c d z f := by
  simp only [atMark,mul_sub,sum_sub_distrib]

theorem finiteJoin_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (c d : Site)
    (f : Site → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    Tendsto (fun S => finiteJoin β S c d f) atTop (𝓝 (limitJoin β (d-c) f)) := by
  have ht := IsingLattice.Endpoint.majorant_bounded (G_nonneg hβ) hs hf (d-c)
  exact (finiteTotal_tendsto hβ c d f ht).sub (finiteApart_tendsto hβ c d f ht)

/-- The upper tests, summed lower mass, and numerical budgets are
separate hypotheses. The price and errors can vary with the mark and
the finite volume. A discarded z may use price zero and upper error
equal to its entire nonnegative site mass. -/
def MarkBounds (β : ℝ) (S : Finset Site) (c d : S) (f : Site → ℝ) (θ η : ℝ) : Prop :=
  ∃ p u l : S → ℝ,
    (∀ z, atMark β S c d z f ≤ p z * ref β f + u z) ∧
    (∀ z, atMark β S c d z (fun v => 1-f v) ≤ p z * ref β (fun v => 1-f v) + u z) ∧
    (∀ z, p z - siteMass (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z ≤ l z) ∧
    0 ≤ ∑ z, l z ∧ (∑ z, p z) + 2*(∑ z, u z) ≤ θ ∧ (∑ z, u z) + (∑ z, l z) ≤ η

private theorem complement_estimate {p u l f N R : ℝ} (hr : 0 ≤ R) (hr' : R ≤ 1)
    (hf : f ≤ p*R+u) (hc : N-f ≤ p*(1-R)+u) (hl : p-N ≤ l)
    (hn : 0 ≤ l) (hm : p+2*u ≤ θ) (he : u+l ≤ η) :
    N ≤ θ ∧ |f-N*R| ≤ η := by
  have h₁ := mul_le_mul_of_nonneg_right hl hr
  have h₂ := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hr')
  have hx := mul_le_of_le_one_right hn hr'
  have hy := mul_le_of_le_one_right hn (sub_le_self (1:ℝ) hr)
  exact ⟨by linarith only [hf,hc,hm],abs_le.mpr ⟨by linarith only [hc,h₂,he,hy],
    by linarith only [hf,h₁,he,hx]⟩⟩

theorem mark_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site)
    (c d : S) (f : Site → ℝ) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1)
    (h : MarkBounds β S c d f θ η) :
    finiteJoin β S c d (fun _ => 1) ≤ θ ∧
      |finiteJoin β S c d f - finiteJoin β S c d (fun _ => 1)*ref β f| ≤ η := by
  obtain ⟨p,u,l,hf,hc,hl,hn,hm,he⟩ := h
  obtain ⟨hr,hr'⟩ := ref_mem hβ hs f h0 h1
  have hb := ref_complement hβ hs f (fun v => (abs_of_nonneg (h0 v)).trans_le (h1 v))
  apply complement_estimate hr hr' _ _ _ hn hm he
  · rw [← sum_atMark hβ S c d,sum_mul,← sum_add_distrib]
    exact sum_le_sum fun z _ => hf z
  · rw [← sum_atMark hβ S c d,← sum_atMark hβ S c d,← sum_sub_distrib,sum_mul,
      ← sum_add_distrib,← hb]
    exact sum_le_sum fun z _ => by rw [← atMark_complement]; exact hc z
  · rw [← sum_atMark hβ S c d,← sum_sub_distrib]
    exact sum_le_sum fun z _ => by rw [atMark_one]; exact hl z
/-- Any positive finite boundary error is permitted, at each fixed β. -/
def MarkedAt (β : ℝ) (c d : Site) (f : Site → ℝ) (θ η : ℝ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∀ᶠ S : Finset Site in atTop, ∀ u v : S, u.val = c → v.val = d →
    MarkBounds β S u v f (θ+ξ) (η+ξ)

private theorem close_slack {u v : ℝ} (h : ∀ ξ : ℝ, 0 < ξ → u ≤ v + ξ) : u ≤ v := by
  by_contra! he
  have h' := h ((u-v)/2) (by linarith)
  linarith

theorem mark_limit (hβ : 0 ≤ β) (hs : Summable (G β)) (c d : Site)
    (f : Site → ℝ) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1)
    (h : MarkedAt β c d f θ η) :
    limitJoin β (d-c) (fun _ => 1) ≤ θ ∧
      |limitJoin β (d-c) f - limitJoin β (d-c) (fun _ => 1)*ref β f| ≤ η := by
  have hN := finiteJoin_tendsto hβ hs c d (fun _ => 1) (fun _ => le_of_eq abs_one)
  have hf := finiteJoin_tendsto hβ hs c d f (fun v => (abs_of_nonneg (h0 v)).trans_le (h1 v))
  have hev (ξ : ℝ) (hξ : 0 < ξ) :
      ∀ᶠ S : Finset Site in atTop, finiteJoin β S c d (fun _ => 1) ≤ θ+ξ ∧
      |finiteJoin β S c d f - finiteJoin β S c d (fun _ => 1)*ref β f| ≤ η+ξ := by
    filter_upwards [h ξ hξ,eventually_site c,eventually_site d] with S hS hc hd
    exact mark_bounds hβ hs S ⟨c,hc⟩ ⟨d,hd⟩ f h0 h1 (hS _ _ rfl rfl)
  exact ⟨close_slack fun ξ hξ => le_of_tendsto hN ((hev ξ hξ).mono fun _ hx => hx.1),
    close_slack fun ξ hξ => le_of_tendsto (hf.sub (hN.mul_const _)).abs
      ((hev ξ hξ).mono fun _ hx => hx.2)⟩

/-- When f is invariant under the root difference, the entire reference
term disappears from the separated-root covariance. Common translation
has already disappeared in the definition of the price reference. -/
theorem far_from_marks (hβ : 0 ≤ β) (hs : Summable (G β)) (c d : Site)
    (f : Site → ℝ) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1)
    (hshift : ∀ v, f (v+(d-c)) = f v)
    (h : MarkedAt β c d f θ η) :
    1 - limitApart β (d-c) (fun _ => 1) ≤ θ ∧
      |limitApart β (d-c) f - limitApart β (d-c) (fun _ => 1)*limitTotal β (d-c) f| ≤ η := by
  obtain ⟨hN,hU⟩ := mark_limit hβ hs c d f h0 h1 h
  unfold limitJoin at hN hU
  rw [limitTotal_one hβ hs] at hN hU
  rw [← ref_total β (d-c) f hshift] at hU
  exact ⟨hN,by rw [← abs_neg]; convert hU using 2; ring⟩

end
end IsingLattice.FreeEndpoint
