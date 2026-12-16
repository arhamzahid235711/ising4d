import Ising4D.formal.BoxResponse
import Ising4D.formal.ArmRestoration

/-!
# Signed local tests at two temperatures

Cut only bonds meeting the exterior. Keeping all the isolated vertices
lets the same signed test be used at both temperatures. The volume
factor below counts only active bonds, irrespective of the size of S.
The common upper bound M is supplied by the full upper-temperature
correlation. There is no division by a depleted-graph spin correlation.
-/

namespace IsingLattice.Temperature
noncomputable section
open IsingCurrent IsingCurrent.Hellinger CurrentSwitch Finset Real
open scoped Classical

variable {S : Finset Site} {o : Site} {m R : ℕ} {β γ B C M d e : ℝ}
variable {u : bonds S → ℝ} {A : Bits S}

def cut (S : Finset Site) (o : Site) (R : ℕ) (u : bonds S → ℝ) :=
  eraseSites (spinGraph S) (exitRegion S o R) u

theorem cut_zero (f : bonds S) (hf : incident (spinGraph S) (exitRegion S o R) f) :
    cut S o R u f = 0 := by simp [cut, eraseSites, eraseBonds, replaceOn, hf]

theorem cut_same (f : bonds S) (hf : ¬incident (spinGraph S) (exitRegion S o R) f) :
    cut S o R u f = u f := by simp [cut, eraseSites, eraseBonds, replaceOn, hf]

theorem cut_valid (o : Site) (R : ℕ) (hu : ∀ f, u f ∈ Set.Icc 0 1) :
    ∀ f, cut S o R u f ∈ Set.Icc 0 1 := by
  intro f
  by_cases hf : incident (spinGraph S) (exitRegion S o R) f
  · rw [cut_zero f hf]; exact ⟨le_rfl,zero_le_one⟩
  · rw [cut_same f hf]; exact hu f

theorem cut_supported (S : Finset Site) (o : Site) (R : ℕ) (u : bonds S → ℝ) :
    SupportedIn S o R (cut S o R u) := by
  intro f hf
  have he : ¬ incident (spinGraph S) (exitRegion S o R) f :=
    fun h => hf (cut_zero f h)
  exact ⟨not_lt.mp (not_or.mp he).1,not_lt.mp (not_or.mp he).2⟩

theorem cut_scale (o : Site) (R : ℕ) (u : bonds S → ℝ) (β : ℝ) :
    profile (cut S o R u) β = cut S o R (profile u β) := by
  funext f
  by_cases hf : incident (spinGraph S) (exitRegion S o R) f
  · rw [cut_zero f hf,profile,cut_zero f hf,mul_zero]
  · rw [cut_same f hf,profile,cut_same f hf]; rfl

def window (S : Finset Site) (o : Site) (m : ℕ) (f : bonds S) : Prop :=
  radiusAt S o ((spinGraph S).left f) ≤ m

theorem cut_gap (S : Finset Site) (o : Site) (m R : ℕ) :
    SpansGap (spinGraph S) (radiusAt S o) m R (window S o m)
      (incident (spinGraph S) (exitRegion S o R)) := by
  left
  refine ⟨fun _ h => h, ?_⟩
  intro f hf
  have ht := radiusAt_height S o f
  rcases hf with hf|hf
  · exact le_of_lt hf
  · change R < radiusAt S o ((spinGraph S).right f) at hf
    omega

def exitLoss (B C : ℝ) (R : ℕ) : ℝ :=
  hitExitFactor B C * crossingLog R / (R : ℝ)^2

/-- Relative costs e of one truncation and d of the change of source
mass after truncation. Repeated terminals can use the first case. -/
def Source (S : Finset Site) (o : Site) (m R : ℕ) (β γ B C : ℝ)
    (A : Bits S) (M e d : ℝ) : Prop :=
  (A = 0 ∧ 1 ≤ M ∧ 0 ≤ M*e ∧ 0 ≤ M*d) ∨
  ∃ a b : S, A = pair a b ∧ radiusAt S o a ≤ m ∧ radiusAt S o b ≤ m ∧
    G γ (b.val - a.val) ≤ M ∧ exitLoss B C R ≤ M*e ∧ (γ - β) * load C R ≤ M*d

variable (g : GapScale γ B C m R)
variable (hu : ∀ f, u f ∈ Set.Icc 0 1) (hA : Source S o m R β γ B C A M e d)

include hu hA in
theorem Source.upper {t : ℝ} (ht : 0 ≤ t) (htg : t ≤ γ) :
    correlation (spinGraph S) (profile u t) A ≤ M := by
  rcases hA with ⟨rfl,hM,_⟩ | ⟨x,y,rfl,_,_,hM,_⟩
  · rw [correlation_zero _ _ (profile_nonneg _ (fun f => (hu f).1) ht)]
    exact hM
  · exact (spin_corr_le S _ γ (profile_nonneg _ (fun f => (hu f).1) ht) (ht.trans htg)
      (fun f => (mul_le_of_le_one_right ht (hu f).2).trans htg) x y).trans hM

include g hu hA in
theorem Source.cut_loss {t : ℝ} (ht : 0 ≤ t) (htg : t ≤ γ) :
    correlation (spinGraph S) (profile u t) A -
      correlation (spinGraph S) (profile (cut S o R u) t) A ≤ M * e := by
  have hj := profile_nonneg u (fun f => (hu f).1) ht
  have hk := profile_nonneg _ (fun f => (cut_valid o R hu f).1) ht
  rcases hA with ⟨rfl,_,he,_⟩ | ⟨x,y,rfl,hx,hy,_,he,_⟩
  · rwa [correlation_zero _ _ hj, correlation_zero _ _ hk, sub_self]
  · have hg := g.gap
    have hh := (exitbox_rate g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared
      g.large S (profile u t) hj (fun f => (mul_le_of_le_one_right ht (hu f).2).trans htg)
      o x y (by omega) (by omega)).2
    have hn : ¬(x ∈ exitRegion S o R ∨ y ∈ exitRegion S o R) := by
      simp only [exitRegion, Set.mem_setOf_eq]
      omega
    have hl := hole_to_hit (spinGraph S) (profile u t) (exitRegion S o R) x y hj
    rw [remaining,if_neg hn] at hl
    rw [cut_scale]
    exact hl.trans (hh.trans he)

include g hu hA in
theorem Source.truncation {t : ℝ} (ht : 0 ≤ t) (htg : t ≤ γ)
    (F : Counts (bonds S) → ℝ) (hw : Observes (window S o m) F)
    (hf : ∀ n, |F n| ≤ 1) :
    |observe (spinGraph S) (profile u t) A F -
      observe (spinGraph S) (profile (cut S o R u) t) A F| ≤
      M * (e + 2 * gapError B C m R) := by
  have hv := cut_valid o R hu
  have hj := profile_nonneg u (fun f => (hu f).1) ht
  have hk := profile_nonneg _ (fun f => (hv f).1) ht
  have hc : profile (cut S o R u) t ≤ profile u t := by
    rw [cut_scale]
    intro f
    by_cases he : incident (spinGraph S) (exitRegion S o R) f
    · rw [cut_zero f he]; exact hj f
    · rw [cut_same f he]
  have h := g.sgdom_gap_tv S o _ _ _ _ hk hc
    (fun f => (mul_le_of_le_one_right ht (hu f).2).trans htg)
    (fun f he => by rw [cut_scale,cut_same f he]) (cut_gap S o m R) A F hw hf
  apply h.trans
  rw [mul_add,mul_comm M (2 * gapError B C m R)]
  exact add_le_add (Source.cut_loss g hu hA ht htg) (mul_le_mul_of_nonneg_left
    (Source.upper hv hA ht htg) (mul_nonneg zero_le_two g.error_nonneg))

include g hu hA in
theorem Source.change (hβ : 0 ≤ β) (hb : β ≤ γ) :
    correlation (spinGraph S) (profile (cut S o R u) γ) A -
      correlation (spinGraph S) (profile (cut S o R u) β) A ≤ M * d := by
  have hv := cut_valid o R hu
  have hv₀ (f) := (hv f).1
  rcases hA with ⟨rfl,_,_,hd⟩ | ⟨x,y,rfl,hx,hy,_,_,hd⟩
  · rwa [correlation_zero _ _ (profile_nonneg _ hv₀ g.top_nonneg),
      correlation_zero _ _ (profile_nonneg _ hv₀ hβ), sub_self]
  · have hg := g.lt.le
    exact (increment (spinGraph S) _ (majorant S γ) hv₀ hβ hb
      (majorant_le g.top_nonneg hv) x y).trans ((mul_le_mul_of_nonneg_left
        ((cut_supported S o R u).response_le hv g.top_nonneg g.infrared x y
          (hx.trans hg) (hy.trans hg)) (sub_nonneg.mpr hb)).trans hd)

def heatLoss (β γ C : ℝ) (R : ℕ) : ℝ :=
  (γ - β)^2 * (load C R + γ⁻¹) * volume R

def price (β γ B C : ℝ) (m R : ℕ) (e d : ℝ) : ℝ :=
  2 * (e + 2 * gapError B C m R) + 2 * √(d + heatLoss β γ C R)

include g hu hA in
theorem Source.midpoint (hβ : 0 ≤ β) (hb : β ≤ γ) (hg : 0 < γ)
    (F : Counts (bonds S) → ℝ) (hf : ∀ n, |F n| ≤ 1) :
    |observe (spinGraph S) (profile (cut S o R u) β) A F -
      observe (spinGraph S) (profile (cut S o R u) γ) A F| ≤
      M * (2 * √(d + heatLoss β γ C R)) := by
  have hv := cut_valid o R hu
  have hs := cut_supported S o R u
  have hu₀ (f) := (hv f).1
  have hM := Source.upper hv hA hg.le le_rfl
  have hm := (correlation_nonneg (spinGraph S) _ A (profile_nonneg _ hu₀ hg.le)).trans hM
  have hr (f : bonds S) (h : cut S o R u f ≠ 0) :=
    hs.response_le hv hg.le g.infrared ((spinGraph S).left f) ((spinGraph S).right f)
      (hs f h).1 (hs f h).2
  apply (temperature_observe (spinGraph S) _ (majorant S γ) hu₀ hβ hb hg
    (majorant_le hg.le hv) (load_pos g.ir_nonneg R).le (hs.total hv) hr A hM
    (Source.change g hu hA hβ hb) F hf).trans_eq
  unfold heatLoss
  rw [← mul_add,← mul_assoc M M,← sq,sqrt_mul (sq_nonneg M),sqrt_sq hm]
  ring

include g hu hA in
/-- The finite, signed, uniform-in-domain comparison behind lem:tempTV.
The same upper mass M multiplies every relative error. -/
theorem compare (hβ : 0 ≤ β) (hb : β ≤ γ) (hg : 0 < γ)
    (F : Counts (bonds S) → ℝ) (hw : Observes (window S o m) F)
    (hf : ∀ n, |F n| ≤ 1) :
    |observe (spinGraph S) (profile u β) A F - observe (spinGraph S) (profile u γ) A F| ≤
      M * price β γ B C m R e d := by
  have h₀ := Source.truncation g hu hA hβ hb F hw hf
  have h₁ := Source.truncation g hu hA hg.le le_rfl F hw hf
  have hm := Source.midpoint g hu hA hβ hb hg F hf
  rw [abs_le] at h₀ h₁ hm ⊢
  unfold price
  constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,hm.1,hm.2]

end
end IsingLattice.Temperature
