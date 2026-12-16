import Ising4D.formal.MixedMoment
import Ising4D.formal.EarlyLimit

/-!
# Comparing the two powered terminal rules on inner counts

The local event may couple both colours. Hold one terminal fixed and
integrate its current first. This produces a bounded test for the
other colour, of norm at most the fixed correlation. No division by
a finite-volume correlation or by a reduced row is used.
-/

namespace IsingCurrent.Detector
noncomputable section
open Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [LinearOrder V]
variable (G : Bonds E V) (r : V → ℕ) (J : E → ℝ) (w : ℝ)

/-- Absolute, one-sided comparison on inner counts. The factor c is an
upper bound on the external row mass with weights H. -/
def LocalUpper (a : V) (s : ℕ) (H : V → ℝ) (c δ : ℝ) : Prop :=
  ∀ F : Counts E → ℝ, Observes (inside G r s) F →
    ∀ M : ℝ, (∀ n, 0 ≤ F n) → (∀ n, F n ≤ M) →
      ∑ x, H x * observe G J (pair a x) F ≤ c * singleDraw G J w a F + δ * M

theorem local_first (a b y : V) (hJ : ∀ e, 0 ≤ J e)
    {H : V → ℝ} {s : ℕ} {c δ : ℝ} (h : LocalUpper G r J w a s H c δ)
    (P : Event E) (hu : Uses (inside G r s) P) :
    ∑ x, H x * pairEvent G J a x b y P ≤
      c * (∑ x, w * pairEvent G J a x b y P) + δ * correlation G J (pair b y) := by
  let F := fun n => observe G J (pair b y) (eventTest P n)
  have ho : Observes (inside G r s) F := by
    intro n n' hn
    apply congrArg (observe G J (pair b y))
    exact funext fun m => hu.eventTest n m n' m hn (fun _ _ => rfl)
  have h0 (n) : 0 ≤ F n := by
    apply observe_nonneg _ _ _ hJ
    intro m
    unfold eventTest
    split <;> simp
  have h1 (n) : F n ≤ correlation G J (pair b y) := by
    have hi := observe_abs_le G J (pair b y) hJ (eventTest_bound P n)
    rw [mul_one] at hi
    exact (le_abs_self _).trans hi
  simp only [pairEvent,pairW_observe _ _ _ _ _ _ (eventTest_bound P)]
  exact h F ho _ h0 h1

theorem local_second (a b x : V) (hJ : ∀ e, 0 ≤ J e)
    {H : V → ℝ} {s : ℕ} {c δ : ℝ} (h : LocalUpper G r J w b s H c δ)
    (P : Event E) (hu : Uses (inside G r s) P) :
    ∑ y, H y * pairEvent G J a x b y P ≤
      c * (∑ y, w * pairEvent G J a x b y P) + δ * correlation G J (pair a x) := by
  let Q : Event E := fun m n => P n m
  have hq : Uses (inside G r s) Q := fun m n m' n' hm hn => hu n m n' m' hn hm
  have he (y : V) : pairEvent G J a x b y P = pairEvent G J b y a x Q :=
    pairW_comm _ _ _ _ _ (eventTest P)
  simp only [he]
  exact local_first G r J w b a x hJ h Q hq

theorem local_powered (a b : V) (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w)
    {H L : V → ℝ} (hn : ∀ x, 0 ≤ H x) (hl : ∀ y, 0 ≤ L y)
    (ha : ∑ x, H x * correlation G J (pair a x) ≤ 1)
    (hb : row G J w b ≤ 1) {s : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (hH : LocalUpper G r J w a s H 1 δ) (hL : LocalUpper G r J w b s L (27/20) δ) :
    ∑ x, ∑ y, H x * L y * pairEvent G J a x b y (FarApart G a b) ≤
      (27/20) * massAt G J w a b (Local G r s a b) + (47/20) * δ := by
  let P := Local G r s a b
  have hu := uses_local G r s s a b le_rfl
  let B := ∑ x, ∑ y, H x * w * pairEvent G J a x b y P
  have h₁ : B ≤ massAt G J w a b P + δ := by
    unfold B massAt
    rw [sum_comm, sum_comm (f := fun x y => w^2 * pairEvent G J a x b y P)]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_of_le_one_right hd hb))
    rw [row,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have hi := mul_le_mul_of_nonneg_left (local_first G r J w a b y hJ hH P hu) hw
    simp only [one_mul,mul_add,mul_sum] at hi
    apply le_trans _ (le_trans hi _)
    · exact le_of_eq (sum_congr rfl fun x _ => by ring)
    · exact le_of_eq (congrArg₂ (·+·) (sum_congr rfl fun x _ => by ring) (by ring))
  have h₂ : ∑ x, ∑ y, H x * L y * pairEvent G J a x b y (FarApart G a b) ≤
      (27/20) * B + δ := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_of_le_one_right hd ha))
    rw [show (27/20) * B = ∑ x, (27/20) * ∑ y, H x * w * pairEvent G J a x b y P by
      unfold B; rw [mul_sum],mul_sum _ _ δ,←sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hi := mul_le_mul_of_nonneg_left (local_second G r J w a b x hJ hL P hu) (hn x)
    simp only [mul_add,mul_sum] at hi
    apply le_trans _ (le_trans hi _)
    · apply sum_le_sum
      intro y _
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left (pairEvent_mono G J a b x y hJ _ _
        (apart_local G r a b s)) (mul_nonneg (hn x) (hl y))
    · rw [mul_sum]
      exact le_of_eq (congrArg₂ (·+·) (sum_congr rfl fun y _ => by ring) (by ring))
  change _ ≤ 27/20 * massAt _ _ _ _ _ P + _
  linarith only [h₁,h₂]

end
end IsingCurrent.Detector

namespace IsingLattice.FreeEndpoint
noncomputable section
open Filter Finset IsingCurrent Detector IsingLattice.Endpoint Thermal
open scoped Topology

variable {β : ℝ}

def finiteMixed (i : Fin 4) (β : ℝ) (e : Site) (S : Finset Site) : ℝ :=
  ∑' p : Site × Site, heavy i β p.1 * light i β (p.2-e) * AG.restrictedJ β 0 e S p

theorem finiteMixed_tendsto (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) (e : Site) :
    Tendsto (finiteMixed i β e) atTop (𝓝 (mixedMass i β e)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun (S : Finset Site) (p : Site × Site) =>
      heavy i β p.1 * light i β (p.2-e) * AG.restrictedJ β 0 e S p)
    (mixed_majorant i hβ hs e)
    (fun p => (AG.restrictedJ_tendsto hβ.le 0 e p).const_mul _)
    (Eventually.of_forall fun S p => ?_)
  have hp := mul_nonneg (heavy_nonneg i hβ hs p.1) (light_nonneg i hβ hs (p.2-e))
  rw [norm_mul,Real.norm_eq_abs (heavy _ _ _ * light _ _ _),abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ hp
  simpa only [sub_zero] using AG.restrictedJ_bound hβ.le 0 e S p

theorem finiteMixed_in (i : Fin 4) (hβ : 0 < β) (S : Finset Site) (a b : S) (ha : a.val = 0) :
    finiteMixed i β b.val S =
      ∑ x : S, ∑ y : S, heavy i β x.val * light i β (y.val-b.val) *
        pairEvent (spinGraph S) (fun _ => β) a x b y (FarApart (spinGraph S) a b) := by
  have hz (p : Site × Site) (hp : p ∉ S ×ˢ S) :
      heavy i β p.1 * light i β (p.2-b.val) * AG.restrictedJ β 0 b S p = 0 := by
    rw [show AG.restrictedJ β 0 b S p = 0 from
      if_neg fun h => hp (mem_product.mpr ⟨h.2.1,h.2.2.2⟩),mul_zero]
  rw [finiteMixed,tsum_eq_sum hz,sum_product,←sum_coe_sort]
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_coe_sort]
  refine sum_congr rfl fun y _ => ?_
  rw [AG.restrictedJ,if_pos ⟨ha ▸ a.property,x.property,b.property,y.property⟩,
    ←ha,finiteJ_eq S hβ.le a x b y]
  rfl

theorem heavy_row (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    (S : Finset Site) (a : S) (ha : a.val = 0) :
    ∑ x : S, heavy i β x.val * correlation (spinGraph S) (fun _ => β) (pair a x) ≤ 1 := by
  refine le_trans ?_ (IsingCurrent.Endpoint.translated_mass (embedSites S)
    (heavy_mass i hβ hs) (fun x =>
      mul_nonneg (heavy_nonneg i hβ hs x) (G_nonneg hβ.le _)) a)
  refine sum_le_sum fun x _ => ?_
  change heavy i β x.val * _ ≤ heavy i β (x.val-a.val) * G β (x.val-a.val)
  rw [ha,sub_zero,←finiteCorr_embed_pair]
  apply mul_le_mul_of_nonneg_left _ (heavy_nonneg i hβ hs _)
  simpa only [ha,sub_zero] using finiteCorr_pair_le S hβ.le le_rfl a.val x.val

/-- An upper comparison for the powered weights with the ordinary row.
The two statements need only concern the first and second root, respectively.
The external denominators are fixed on the entire finite-volume net. -/
def PoweredAt (i : Fin 4) (β : ℝ) (e : Site) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ S : Finset Site in atTop, ∀ a b : S, a.val = 0 → b.val = e →
    LocalUpper (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a s
      (fun x => heavy i β x.val) 1 δ ∧
    LocalUpper (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ b s
      (fun y => light i β (y.val-b.val)) (27/20) δ

theorem mixed_bound (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    (e : Site) (s : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hp : PoweredAt i β e s δ) :
    mixedMass i β e ≤ (27/20) * qR β e s + (47/20) * δ := by
  have ht := (finiteLocalQ_tendsto hβ.le hs e (box s)).const_mul (27/20)
  apply le_of_tendsto_of_tendsto (finiteMixed_tendsto i hβ hs e) (ht.add_const (47/20 * δ))
  filter_upwards [hp,eventually_site 0,eventually_site e] with S hS h0 he
  let a : S := ⟨0,h0⟩
  let b : S := ⟨e,he⟩
  obtain ⟨hH,hL⟩ := hS a b rfl rfl
  rw [finiteMixed_in i hβ S a b rfl,finiteLocalQ_in β S s a b rfl]
  exact local_powered _ _ _ _ a b (fun _ => hβ.le) (inv_nonneg.mpr (chi_pos hβ.le hs).le)
    (fun x => heavy_nonneg i hβ hs x.val) (fun y => light_nonneg i hβ hs (y.val-b.val))
    (heavy_row i hβ hs S a rfl) (row_bound hβ.le hs S b) hd hH hL

/-- The radius and the volume threshold can depend on both temperature
and orientation. Relative errors need not tend to zero. -/
def PoweredEarly (i : Fin 4) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, ∀ e, l1 e = 1 → ∃ s,
    qR (betaC-t) e s ≤ (21/20) * q (betaC-t) ∧
    PoweredAt i (betaC-t) e s (q (betaC-t)/40)

theorem mixed_of_powered (i : Fin 4) (htilt : PoweredEarly i) :
    MixedComparison i := by
  filter_upwards [eventual_logSize_lower ordered_nonempty,htilt] with t ht h e he
  obtain ⟨ht,hc,_⟩ := ht
  have hβ := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hβ.le (sub_lt_self _ ht)
  have hq := q_pos hβ.le hs
  obtain ⟨s,hR,hp⟩ := h e he
  have h₁ := mixed_bound i hβ hs e s (by positivity) hp
  linarith only [hR,h₁,hq]

theorem spatialD_of_powered (i : Fin 4) {A E : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hB : ∀ᶠ t in 𝓝[>] 0, B t ≤ A * T t)
    (htilt : PoweredEarly i) (he : ClippedEstimate i E) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) :=
  spatialD_of_mixed i hA hE hB (mixed_of_powered i htilt) he

end
end IsingLattice.FreeEndpoint
