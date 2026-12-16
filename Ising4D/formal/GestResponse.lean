import Ising4D.formal.GestFree

/-!
# Actual charge against a finite exterior test

Every error is absolute. In particular, no survival probability is
used as a divisor. The three T⁻³ terms with coefficient one arise
from the old charge limit, the local limit at the pivot and the
bounded product test. An additional T⁻³ rides inside the earlier
price, multiplied by the relative loss.
-/

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent Charges Cylinder Depleted Filter Thermal Narrow Finset
open scoped Classical Topology

variable {S : Finset Site} {γ t C K : ℝ}

structure Fitted (t γ : ℝ) (hγ : 0 ≤ γ) (hs : Summable (G γ)) (S : Finset Site) : Prop where
  origin : (0:Site) ∈ S
  edges : incidentEdges 0 ⊆ window S
  pay : |(palmWeights hγ hs 0).avg (oldCost γ S) - (g γ - (chi γ)⁻¹^2)| ≤ toll t
  earlier : |(palmWeights hγ hs 0).avg (localCost γ S (radius 455 t) (radius 445 t)) -
    w γ (radius 455 t) (radius 445 t)| ≤ toll t
  price : ∀ P, |localCost γ S (radius 395 t) (radius 385 t) P -
    localPrice (U γ (radius 395 t)) (radius 385 t) P| ≤ toll t
  separate : (palmWeights hγ hs 0).Split (fun P => box (radius 385 t) ∩ P)
    (fun P => P \ box (radius 330 t)) (toll t)
  factor : ∀ p a b : S, p.val = 0 → maxRadius a.val ≤ radius 350 t →
    maxRadius b.val ≤ radius 350 t → ∀ P,
    |splitCost t γ p P - localCost γ S (radius 395 t) (radius 385 t) P * farTest t γ a b P| ≤
      32*γ*toll t

theorem fitted :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))),
      ∀ᶠ S : Finset Site in atTop, Fitted t (betaC-s) hγ hs S := by
  filter_upwards [T_atTop.eventually_gt_atTop 0,wall_eq,deep_integral 3,
    palm_split (a := 330) (b := 385) (by norm_num) (by norm_num) 3]
    with t ht hw hi hp s h₁ h₂ hγ hs
  have he : 0 < toll t := one_div_pos.mpr (pow_pos ht _)
  let γ := betaC-s
  filter_upwards [eventually_site 0,eventually_window (incidentEdges 0),
    close_limit (old_limit hγ hs) he,local_mean hγ hs (radius 455 t) (radius 445 t) he,
    local_uniform hγ hs (radius 395 t) (radius 385 t) he,hi s h₁ h₂]
    with S h0 hE hOld hMean hLocal hFactor
  refine ⟨h0,hE,hOld,hMean,hLocal,?_,?_⟩
  · have h := hp s h₁ h₂ hγ hs
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
    exact h
  intro p a b h ha hb P
  have hx : ∀ x ∈ inner (radius 385 t) P, maxRadius x ≤ radius 385 t :=
    fun _ hz => maxRadius_le.mpr hz.2
  have hz : ∀ x ∈ far (radius 330 t) P, radius 330 t < maxRadius x :=
    fun _ hz => lt_of_not_ge (fun hh => hz.2 (maxRadius_le.mp hh))
  exact hFactor (C := wall t) (p := p) (a' := a) (b' := b) h hx hz le_rfl hw.1.symm.le ha hb

theorem Fitted.compare {hγ : 0 ≤ γ} {hs : Summable (G γ)}
    (x : Fitted t γ hγ hs S) (p a b : S) (hp : p.val = 0)
    (ha : maxRadius a.val ≤ radius 350 t) (hb : maxRadius b.val ≤ radius 350 t) :
    let W := palmWeights hγ hs 0
    |W.avg (splitCost t γ p) -
      w γ (radius 395 t) (radius 385 t) * W.avg (farTest t γ a b)| ≤
        (48*γ+2)*toll t := by
  intro W
  let f := localPrice (U γ (radius 395 t)) (radius 385 t)
  let g := farTest t γ a b
  let z := localCost γ S (radius 395 t) (radius 385 t)
  have hg (P) : |g P| ≤ 1 := far_abs hγ hs t a b P
  have hf (P) : |f P * g P| ≤ 16*γ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg P)).trans (local_bound hγ hs _ _ P)
  have hm (P) : |splitCost t γ p P - f P * g P| ≤ 32*γ*toll t + toll t := by
    refine (abs_sub_le _ (z P * g P) _).trans (add_le_add (x.factor p a b hp ha hb P) ?_)
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg P)).trans (x.price P)
  have h1 := avg_close W hf hm
  have h2 := free_split hγ hs a b (radius 395 t) (radius 385 t) x.separate
  refine (abs_sub_le _ (W.avg (fun P => f P * g P)) _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

def allowance (C t γ : ℝ) : ℝ := (chi γ)⁻¹^2 +
  3*(C*relative t) * (w γ (radius 455 t) (radius 445 t) + toll t) + (112*γ+3)*toll t

theorem Priced.response (h : Priced K C t γ S) (x : Fitted t γ h.nonneg h.sum S)
    (a b : S) (ha : maxRadius a.val ≤ radius 350 t) (hb : maxRadius b.val ≤ radius 350 t) :
    |g γ - w γ (radius 395 t) (radius 385 t) *
      (palmWeights h.nonneg h.sum 0).avg (farTest t γ a b)| ≤ allowance C t γ := by
  let p : S := ⟨0,x.origin⟩
  let W := palmWeights h.nonneg h.sum 0
  let f := localCost γ S (radius 455 t) (radius 445 t)
  have h₁ := x.pay
  have h₂ := h.integrated p rfl x.edges
  have h₃ := x.compare p a b rfl ha hb
  have h₄ : W.avg f ≤ w γ (radius 455 t) (radius 445 t) + toll t :=
    sub_le_iff_le_add'.mp (abs_le.mp x.earlier).2
  have hp := mul_le_mul_of_nonneg_left h₄
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg h.cost h.valid.relative_pos.le))
  have h₀ : |g γ - W.avg (oldCost γ S)| ≤ (chi γ)⁻¹^2 + toll t := by
    rw [abs_sub_comm] at h₁
    refine (abs_sub_le _ (g γ - (chi γ)⁻¹^2) _).trans (add_le_add ?_ h₁)
    rw [sub_sub_cancel,abs_of_nonneg (sq_nonneg _)]
  refine (abs_sub_le _ (W.avg (oldCost γ S)) _).trans ((add_le_add h₀
    ((abs_sub_le _ (W.avg (splitCost t γ p)) _).trans (add_le_add h₂ h₃))).trans ?_)
  unfold allowance
  linarith only [hp]

theorem response :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))),
      ∀ᶠ S : Finset Site in atTop, ∀ C : ℝ, 0 ≤ C → PricesAt C t (betaC-s) hγ hs S →
      ∀ a b : S, maxRadius a.val ≤ radius 350 t → maxRadius b.val ≤ radius 350 t →
      let γ := betaC-s
      |g γ - w γ (radius 395 t) (radius 385 t) * (palmWeights hγ hs 0).avg (farTest t γ a b)| ≤
        allowance C t γ := by
  obtain ⟨K,hK⟩ := valid_cut
  filter_upwards [hK,fitted] with t ht hf s h₁ h₂ hγ hs
  filter_upwards [hf s h₁ h₂ hγ hs] with S h C hc hp a b ha hb
  have g : Priced K C t (betaC-s) S := ⟨ht,hγ,hs,sub_le_self _ h₁.le,hc,hp⟩
  exact g.response h a b ha hb

end
end IsingLattice.Gest
