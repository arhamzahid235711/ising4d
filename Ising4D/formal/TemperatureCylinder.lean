import Ising4D.formal.TemperatureGap
import Ising4D.formal.FiniteModification

/-!
# Temperature comparison of actual free cylinder laws

The infinite profile u is arbitrary in [0,1] on every bond. No
restriction on the number of modified bonds is needed. All counts in
the window can be tested jointly, with arbitrary signed observations.
-/

namespace IsingLattice.Temperature
noncomputable section
open IsingCurrent IsingCurrent.Hellinger CurrentSwitch Finset Real Filter
open IsingLattice.Cylinder
open scoped Classical Topology

variable {S : Finset Site} {o : Site} {m R : ℕ} {β γ B C M d e : ℝ}
variable {u : Edge → ℝ} {A : Bits Site} {H : Finset Edge}

def Local (H : Finset Edge) (o : Site) (m : ℕ) : Prop :=
  ∀ f ∈ H, maxRadius (f.val.1-o) ≤ m

theorem local_box {k : ℕ} (h : k ≤ m) : Local (Cylinder.window (box k)) 0 m := by
  intro f hf
  rw [sub_zero]
  exact (maxRadius_le.mpr (mem_bonds.mp (mem_window.mp hf)).1.1).trans h

theorem Local.observes (h : Local H o m) (hS : H ⊆ Cylinder.window S)
    (F : Counts H → ℝ) :
    Observes (Temperature.window S o m) (fun n => F (readCounts H S n)) := by
  intro n l he
  simp only [readCounts_eq hS]
  exact congrArg F (funext fun f => he ((embedding hS).edges f) (h _ f.property))

theorem observe_spin (S : Finset Site) (j : bonds S → ℝ) (P : Bits S)
    (F : Counts (bonds S) → ℝ) :
    observe (graph S) j (pad (embedSites S) P) F = observe (spinGraph S) j P F := by
  let i := spinInclusion S
  have he {α : Type} [Zero α] (n : bonds S → α) : pad i.edges n = n :=
    funext fun f => pad_image i.edges n f
  have hz := i.Z_pad j 0
  rw [he,pad_zero] at hz
  have hm (n : Counts (bonds S)) : mass (graph S) j (pad (embedSites S) P) n =
      mass (spinGraph S) j P n := by
    simpa only [he] using i.mass_pad j P n
  simp only [observe,observedRaw,hz,hm]

/-- Uniform loss budgets for the embedded source labels. -/
def FreeSource (o : Site) (m R : ℕ) (β γ B C : ℝ)
    (A : Bits Site) (M e d : ℝ) : Prop :=
  (A = 0 ∧ 1 ≤ M ∧ 0 ≤ M*e ∧ 0 ≤ M*d) ∨
  ∃ a b : Site, A = pair a b ∧ maxRadius (a-o) ≤ m ∧ maxRadius (b-o) ≤ m ∧
    G γ (b-a) ≤ M ∧ exitLoss B C R ≤ M*e ∧ (γ - β) * load C R ≤ M*d

theorem FreeSource.finite (h : FreeSource o m R β γ B C A M e d) :
    ∀ᶠ S : Finset Site in atTop, ∃ P : Bits S,
      A = pad (embedSites S) P ∧ Source S o m R β γ B C P M e d := by
  rcases h with ⟨rfl,hm,he,hd⟩ | ⟨a,b,rfl,ha,hb,hm,he,hd⟩
  · exact Eventually.of_forall fun S => ⟨0,(pad_zero _).symm,Or.inl ⟨rfl,hm,he,hd⟩⟩
  · filter_upwards [eventually_site a,eventually_site b] with S h₁ h₂
    let x : S := ⟨a,h₁⟩
    let y : S := ⟨b,h₂⟩
    exact ⟨pair x y,(pad_pair (embedSites S) x y).symm, Or.inr ⟨x,y,rfl,ha,hb,hm,he,hd⟩⟩

theorem restrict_profile (hu : ∀ f, u f ∈ Set.Icc 0 1) (S : Finset Site) :
    ∀ f, Modified.profile u S f ∈ Set.Icc 0 1 := fun f => hu (label S f)

theorem tested_limit (hu : ∀ f, u f ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t)
    (A : Bits Site) (F : Counts H → ℝ) {Z : ℝ} (hf : ∀ n, |F n| ≤ Z) :
    Tendsto (fun S => observe (graph S) (profile (Modified.profile u S) t) A
      (fun n => F (readCounts H S n))) atTop
      (𝓝 (Modified.tested (profile u t) H A F)) :=
  Modified.tested_tendsto (profile_nonneg u (fun f => (hu f).1) ht) A
    (fun _ => F) F (fun _ => hf) (fun _ => tendsto_const_nhds)

theorem tested_upper (hu : ∀ f, u f ∈ Set.Icc 0 1)
    (hA : FreeSource o m R β γ B C A M e d) {t : ℝ} (ht : 0 ≤ t) (htg : t ≤ γ)
    (F : Counts H → ℝ) {Z : ℝ} (hf : ∀ n, |F n| ≤ Z) :
    |Modified.tested (profile u t) H A F| ≤ M * Z := by
  apply le_of_tendsto (tested_limit hu ht A F hf).abs
  filter_upwards [hA.finite] with S h
  obtain ⟨P,rfl,hP⟩ := h
  rw [observe_spin]
  have hv := restrict_profile hu S
  exact (observe_abs_le (spinGraph S) _ P (profile_nonneg _ (fun f => (hv f).1) ht)
    (fun n => hf (readCounts H S n))).trans
      (mul_le_mul_of_nonneg_right (Source.upper hv hP ht htg) ((abs_nonneg _).trans (hf 0)))

theorem tested_sub (hκ : ∀ f, 0 ≤ u f) (A : Bits Site)
    (F L : Counts H → ℝ) {Z W : ℝ} (hf : ∀ n, |F n| ≤ Z) (hl : ∀ n, |L n| ≤ W) :
    Modified.tested u H A (fun n => F n - L n) =
      Modified.tested u H A F - Modified.tested u H A L := by
  have ht (n) : |F n - L n| ≤ Z + W := (abs_sub _ _).trans (add_le_add (hf n) (hl n))
  apply tendsto_nhds_unique (Modified.tested_tendsto hκ A (fun _ n => F n - L n)
    _ (fun _ => ht) (fun _ => tendsto_const_nhds))
  refine ((Modified.tested_tendsto hκ A (fun _ => F) F (fun _ => hf)
    (fun _ => tendsto_const_nhds)).sub (Modified.tested_tendsto hκ A (fun _ => L) L
    (fun _ => hl) (fun _ => tendsto_const_nhds))).congr fun S => ?_
  exact (observe_sub _ _ _ _ _ (fun _ => hf _) (fun _ => hl _)).symm

theorem tested_mul (u : Edge → ℝ) (A : Bits Site) (F : Counts H → ℝ) (c : ℝ) :
    Modified.tested u H A (fun n => F n * c) = Modified.tested u H A F * c := by
  simp only [Modified.tested,Modified.raw, ← mul_assoc, tsum_mul_right, div_mul_eq_mul_div]

variable (g : GapScale γ B C m R) (hu : ∀ f, u f ∈ Set.Icc 0 1)
variable (hA : FreeSource o m R β γ B C A M e d) (hH : Local H o m)
variable (hβ : 0 ≤ β) (hb : β ≤ γ) (hg : 0 < γ)

include g hu hA hH hβ hb hg in
theorem tested (F : Counts H → ℝ) (hf : ∀ n, |F n| ≤ 1) :
    |Modified.tested (profile u β) H A F - Modified.tested (profile u γ) H A F| ≤
      M * price β γ B C m R e d := by
  apply le_of_tendsto ((tested_limit hu hβ A F hf).sub (tested_limit hu hg.le A F hf)).abs
  filter_upwards [hA.finite,eventually_window H] with S h hS
  obtain ⟨P,rfl,hP⟩ := h
  simp only [Pi.sub_apply,observe_spin]
  exact compare g (restrict_profile hu S) hP hβ hb hg _ (hH.observes hS F)
    (fun n => hf (readCounts H S n))

include g hu hA hH hβ hb hg in
theorem tested_scaled (F : Counts H → ℝ) {Z : ℝ} (hz : 0 < Z) (hf : ∀ n, |F n| ≤ Z) :
    |Modified.tested (profile u β) H A F - Modified.tested (profile u γ) H A F| ≤
      M * price β γ B C m R e d * Z := by
  have h (n) : |F n * Z⁻¹| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hz),← div_eq_mul_inv,div_le_iff₀ hz,one_mul]
    exact hf n
  have ht := tested g hu hA hH hβ hb hg _ h
  rw [tested_mul,tested_mul,← sub_mul,abs_mul,abs_of_pos (inv_pos.mpr hz),
    ← div_eq_mul_inv, div_le_iff₀ hz] at ht
  exact ht

include g hu hA hH hβ hb hg in
/-- Joint TV estimate for any two profiles and non-product test.
The second comparison is charged after integration against the
unnormalised first mass. -/
theorem joint {v : Edge → ℝ} {Q : Bits Site} {N e' d' : ℝ}
    (hv : ∀ f, v f ∈ Set.Icc 0 1) (hq : FreeSource o m R β γ B C Q N e' d')
    (hN : 0 < N) (F : Counts H → Counts H → ℝ) (hf : ∀ n l, |F n l| ≤ 1) :
    |Modified.joint (profile u β) (profile v β) H A Q F -
      Modified.joint (profile u γ) (profile v γ) H A Q F| ≤
      M * N * (price β γ B C m R e d + price β γ B C m R e' d') := by
  let f := fun t n => Modified.tested (profile v t) H Q (F n)
  have h₀ (n) : |f β n| ≤ N := by simpa using tested_upper hv hq hβ hb _ (hf n)
  have h₁ (n) : |f γ n| ≤ N := by simpa using tested_upper hv hq hg.le le_rfl _ (hf n)
  have h₂ := tested_scaled g hu hA hH hβ hb hg (f β) hN h₀
  have h₃ := tested_upper hu hA hg.le le_rfl (fun n => f β n - f γ n)
    (fun n => tested g hv hq hH hβ hb hg _ (hf n))
  rw [tested_sub (profile_nonneg _ (fun e => (hu e).1) hg.le) _ _ _ h₀ h₁] at h₃
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂ h₃).trans_eq (by ring))

end
end IsingLattice.Temperature
