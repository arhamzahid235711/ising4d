import Ising4D.formal.CountMix

/-!
# Detector estimates from comparisons of restricted counts

The inputs read only inner and exterior current counts. In particular
they are not comparisons of labelled terminal laws after conditioning.
Visibility errors remain separate from the count errors, and both are
charged before any normalisation by a disconnection probability.
-/

namespace IsingCurrent.Detector

noncomputable section

open Finset Endpoint
open scoped Classical

variable {E V Γ : Type*}

theorem eventTest_both (P Q : Event E) :
    eventTest (both P Q) = fun n m => eventTest P n m * eventTest Q n m := by
  funext n m
  by_cases hp : P n m <;> by_cases hq : Q n m <;> simp [eventTest,both,hp,hq]

private theorem three_differences {x y x' y' a b c : ℝ}
    (h₁ : |x - x'| ≤ a) (h₂ : |x' - y'| ≤ b) (h₃ : |y - y'| ≤ c) :
    |x - y| ≤ b + a + c := by
  rw [abs_sub_comm] at h₃
  rw [add_comm b]
  exact (abs_sub_le x y' y).trans
    (add_le_add ((abs_sub_le x x' y').trans (add_le_add h₁ h₂)) h₃)

private theorem prod_difference {x y x' y' a b : ℝ} (hx : |x-x'| ≤ a) (hy : |y-y'| ≤ b)
    (h₁ : |y| ≤ 1) (h₂ : |x'| ≤ 1) : |x*y-x'*y'| ≤ a+b := by
  rw [show x*y-x'*y' = (x-x')*y + x'*(y-y') by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) h₁).trans hx)
    ((mul_le_of_le_one_left (abs_nonneg _) h₂).trans hy)

variable [Fintype E] [Fintype V] [LinearOrder V] [AddCommGroup Γ]
variable (G : Bonds E V) (r : V → ℕ) (J : E → ℝ) (ι : V ↪ Γ) (w : ℝ)
variable {a b c d : V} {s N : ℕ} {δ : ℝ}

omit [Fintype V] in
theorem masked_both (N : ℕ) (P Q : Event E) (f : Γ → ℝ) :
    masked G r ι N (both P Q) f = fun n m =>
      eventTest P n m * masked G r ι N Q f n m := by
  funext n m
  rw [masked,masked,eventTest_both,mul_assoc]

theorem PairMix.masses (h : PairMix G r J w a b s N δ)
    (P Q : Event E) (hp : Uses (inside G r s) P) (hq : Uses (outside G r N) Q) :
    |massAt G J w a b (both P Q) - massAt G J w a b P * massAt G J w a b Q| ≤ δ := by
  rw [← draw_event,← draw_event,← draw_event,eventTest_both]
  exact h _ _ hp.eventTest hq.eventTest (eventTest_bound _) (eventTest_bound _)

theorem PairMix.signals (hr : Height G r) (ha : r a ≤ N) (hb : r b ≤ N)
    (hJ : ∀ e, 0 ≤ J e) (hm : total G J ι w a b (fun _ => 1) ≤ 1)
    (h : PairMix G r J w a b s N δ)
    (P Q : Event E) (hp : Uses (inside G r s) P) (hq : Uses (outside G r N) Q)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |signal G J ι w a b (both P Q) f - massAt G J w a b P * signal G J ι w a b Q f| ≤
      δ + unread G r J w a b N + unread G r J w a b N := by
  have h₁ := signal_read G r J ι w a b N ha hb hJ (both P Q) f hf
  have h₂ := h _ _ hp.eventTest (masked_uses G r ι hr N Q hq f)
    (eventTest_bound P) (masked_bound G r ι N Q f hf)
  rw [masked_both] at h₁
  rw [draw_event] at h₂
  apply three_differences h₁ h₂
  rw [← mul_sub,abs_mul,abs_of_nonneg (massAt_nonneg G J w a b hJ P)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((massAt_le G J ι w a b hJ P).trans hm)).trans
    (signal_read G r J ι w a b N ha hb hJ Q f hf)

theorem PairMix.covariances (hr : Height G r) (ha : r a ≤ N) (hb : r b ≤ N)
    (hJ : ∀ e, 0 ≤ J e) (hm : total G J ι w a b (fun _ => 1) ≤ 1)
    (h : PairMix G r J w a b s N δ)
    (P Q : Event E) (hp : Uses (inside G r s) P) (hq : Uses (outside G r N) Q)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |cov G J ι w a b (both P Q) f - massAt G J w a b P * cov G J ι w a b Q f| ≤
      2 * (δ + unread G r J w a b N) := by
  have h₁ := PairMix.signals G r J ι w hr ha hb hJ hm h P Q hp hq f hf
  have h₂ := PairMix.masses G r J w h P Q hp hq
  have ht := total_bound G J ι w a b hJ f hf
  have ht' := (abs_nonneg _).trans ht
  rw [cov_eq,cov_eq]
  let M := total G J ι w a b (fun _ => 1)
  let T := total G J ι w a b f
  let p := massAt G J w a b P
  let q := massAt G J w a b Q
  let X := signal G J ι w a b (both P Q) f
  let Y := signal G J ι w a b Q f
  let u := massAt G J w a b (both P Q)
  rw [show M*X-u*T-p*(M*Y-q*T) = M*(X-p*Y)-(u-p*q)*T by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ht']
  have hk := add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hm).trans h₁)
    ((mul_le_of_le_one_right (abs_nonneg _) (ht.trans hm)).trans h₂)
  exact hk.trans_eq (by ring)

/-- A local indicator tested against a centred terminal difference
costs one comparison and one loss of visible endpoints. -/
theorem PairMix.local_cov (hr : Height G r) (ha : r a ≤ N) (hb : r b ≤ N)
    (hJ : ∀ e, 0 ≤ J e) (hm : total G J ι w a b (fun _ => 1) ≤ 1)
    (h : PairMix G r J w a b s N δ) (P : Event E) (hp : Uses (inside G r s) P)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |cov G J ι w a b P f| ≤ 2 * (δ + unread G r J w a b N) := by
  have he : both P sure = P := by funext n m; simp [both,sure]
  simpa only [he,cov_sure,mul_zero,sub_zero] using
    PairMix.covariances G r J ι w hr ha hb hJ hm h P sure hp (uses_sure _) f hf

theorem PairMove.masses (h : PairMove G r J w a b c d N δ)
    (P : Event E) (hp : Uses (outside G r N) P) :
    |massAt G J w a b P - massAt G J w c d P| ≤ δ :=
  h _ hp.eventTest (eventTest_bound P)

theorem PairMove.signals (hr : Height G r) (ha : r a ≤ N) (hb : r b ≤ N)
    (hc : r c ≤ N) (hd : r d ≤ N)
    (hJ : ∀ e, 0 ≤ J e) (h : PairMove G r J w a b c d N δ)
    (P : Event E) (hp : Uses (outside G r N) P)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |signal G J ι w a b P f - signal G J ι w c d P f| ≤
      δ + unread G r J w a b N + unread G r J w c d N :=
  three_differences (signal_read G r J ι w a b N ha hb hJ P f hf)
    (h _ (masked_uses G r ι hr N P hp f) (masked_bound G r ι N P f hf))
    (signal_read G r J ι w c d N hc hd hJ P f hf)

theorem mass_sure (a b : V) : massAt G J w a b sure = total G J ι w a b (fun _ => 1) := by
  rw [← signal_one G J ι,signal_sure]

theorem PairMove.covariances (hr : Height G r) (ha : r a ≤ N) (hb : r b ≤ N)
    (hc : r c ≤ N) (hd : r d ≤ N) (hJ : ∀ e, 0 ≤ J e)
    (hm : total G J ι w a b (fun _ => 1) ≤ 1)
    (hm' : total G J ι w c d (fun _ => 1) ≤ 1) (h : PairMove G r J w a b c d N δ)
    (P : Event E) (hp : Uses (outside G r N) P)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |cov G J ι w a b P f - cov G J ι w c d P f| ≤
      4*δ + 2*(unread G r J w a b N + unread G r J w c d N) := by
  have ht := PairMove.signals G r J ι w hr ha hb hc hd hJ h sure (uses_sure _) f hf
  rw [signal_sure,signal_sure] at ht
  have hu := PairMove.masses G r J w h sure (uses_sure _)
  rw [mass_sure G J ι,mass_sure G J ι] at hu
  have h₁ := prod_difference hu (PairMove.signals G r J ι w hr ha hb hc hd hJ h P hp f hf)
    ((signal_bound G J ι w a b hJ P f hf).trans ((massAt_le G J ι w a b hJ P).trans hm))
    (by rw [abs_of_nonneg ((abs_nonneg _).trans (total_bound G J ι w c d hJ f hf))]; exact hm')
  have h₂ := prod_difference (PairMove.masses G r J w h P hp) ht
    ((total_bound G J ι w a b hJ f hf).trans hm)
    (by rw [abs_of_nonneg (massAt_nonneg G J w c d hJ P)]
        exact (massAt_le G J ι w c d hJ P).trans hm')
  rw [cov_eq,cov_eq,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  exact (add_le_add h₁ h₂).trans_eq (by ring)


omit [Fintype E] [Fintype V] [LinearOrder V] in
theorem inside_mono {s t : ℕ} {P : Event E}
    (h : Uses (inside G r s) P) (hs : s ≤ t) : Uses (inside G r t) P := by
  apply h.enlarge
  intro e he
  unfold inside above at *
  omega

/-- The three comparisons needed for the error of a single law.
Here s is the support cutoff of the early event. The three exterior
cutoffs are for the early term, the joint loss, and the final local
term, respectively. A certain early event with p=1 needs no estimate
for the first of the three comparisons. -/
theorem cutError_of_mix (hr : Height G r) (C D : Cut) (hR : C.R ≤ D.R)
    (N₁ N₂ N₃ : ℕ) (h₁ : N₁ < C.m) (h₂ : N₂ < D.m)
    (ha₁ : r a ≤ N₁) (hb₁ : r b ≤ N₁) (ha₃ : r a ≤ N₃) (hb₃ : r b ≤ N₃)
    (hJ : ∀ e, 0 ≤ J e) (hm : total G J ι w a b (fun _ => 1) ≤ 1)
    (L : Event E) (hs : s ≤ C.R) (hl : Uses (inside G r s) L)
    {p ε δ₁ δ₂ δ₃ : ℝ} (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hbad : massAt G J w a b (Bad G r C D a b) ≤ p * ε ^ 2)
    (hloss : massAt G J w a b (avoid L (Local G r C.R a b)) ≤ p * ε)
    (hlater : massAt G J w a b (Exterior G r D) ≤ ε)
    (he : (L = sure ∧ p = 1) ∨ (p = massAt G J w a b L ∧
          PairMix G r J w a b s N₁ δ₁ ∧ 2*(δ₁+unread G r J w a b N₁) ≤ p*ε^2))
    (hm₂ : PairMix G r J w a b C.R N₂ δ₂) (he₂ : δ₂ ≤ p*ε^2)
    (hm₃ : PairMix G r J w a b D.R N₃ δ₃)
    (he₃ : 2*(δ₃+unread G r J w a b N₃) ≤ p*ε^2)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    cutError G r J ι w a b C D L p f ≤ 8*p*ε^2 := by
  have hu := (inside_mono G r hl hs).avoid (uses_local G r C.R C.R a b le_rfl)
  apply cutError_bound G r J ι w a b C D L f hJ hp hε hm hbad hloss hlater
  · exact (PairMix.masses G r J w hm₂ _ _ hu (uses_exterior G r D N₂ h₂)).trans he₂
  · rcases he with ⟨rfl,rfl⟩|⟨heq,hmi,hei⟩
    · have hx : avoid sure (Exterior G r C) = opposite (Exterior G r C) := by
        funext n m
        simp [avoid,sure,opposite]
      simpa [hx] using sq_nonneg ε
    · rw [heq] at hei ⊢
      exact (PairMix.covariances G r J ι w hr ha₁ hb₁ hJ hm hmi L _
        hl (uses_exterior G r C N₁ h₁).opposite f hf).trans hei
  · have hcap := C.lu.trans (C.uv.trans (C.vM.trans (C.MR.trans hR)))
    exact (PairMix.local_cov G r J ι w hr ha₃ hb₃ hJ hm hm₃ _
      ((inside_mono G r hu hR).avoid (uses_capped G r C D.R hcap)) f hf).trans he₃

/-- The joint detector and label test uses one root comparison. The
centring terms are also compared, each at the same cutoff. -/
theorem exterior_cov_move (hr : Height G r) (C : Cut) (hn : N < C.m)
    (ha : r a ≤ N) (hb : r b ≤ N) (hc : r c ≤ N) (hd : r d ≤ N)
    (hJ : ∀ e, 0 ≤ J e) (hm : total G J ι w a b (fun _ => 1) ≤ 1)
    (hm' : total G J ι w c d (fun _ => 1) ≤ 1)
    (h : PairMove G r J w a b c d N δ)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |cov G J ι w a b (Exterior G r C) f - cov G J ι w c d (Exterior G r C) f| ≤
      4*δ + 2*(unread G r J w a b N + unread G r J w c d N) :=
  PairMove.covariances G r J ι w hr ha hb hc hd hJ hm hm' h _
    (uses_exterior G r C N hn) f hf

end
end IsingCurrent.Detector
