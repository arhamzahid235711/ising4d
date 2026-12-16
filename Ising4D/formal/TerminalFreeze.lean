import Ising4D.formal.TemperatureTV

/-!
# A fixed endpoint in place of a starred arm

First keep only inner graph changes in the annular comparison.
Multiplying by the full endpoint mass clears its normalisation and
leaves a single finite homogeneous two-point function in front of
the starred arm. The argument is uniform in the inner profile.
-/

namespace IsingLattice.Temperature
noncomputable section
open IsingCurrent IsingCurrent.Hellinger CurrentSwitch Finset Real Filter
open scoped Classical Topology

variable {S : Finset Site} {m R N L : ℕ} {β γ η δ Z : ℝ}

/-- The geometric collar used for the free law also certifies signed
tests in every finite volume with the same full normalisation. -/
theorem Certified.finite_tv (w : Certified β γ N δ)
    (u : bonds S → ℝ) (hu : ∀ f, u f ∈ Set.Icc 0 1) (a y : S)
    (ha : radiusAt S 0 a ≤ N) (hy : radiusAt S 0 y ≤ N)
    (F : Counts (bonds S) → ℝ) (hf : Observes (insideCut S 0 N) F)
    (hz : 0 ≤ Z) (hF : ∀ n, |F n| ≤ Z) :
    |observe (spinGraph S) (profile u β) (pair a y) F -
      observe (spinGraph S) (profile u γ) (pair a y) F| ≤
      G γ (y.val-a.val) * δ * Z := by
  rcases hz.eq_or_lt with rfl | hz
  · have he : F = fun _ => 0 := funext fun n => abs_nonpos_iff.mp (hF n)
    simp [he,observe_const]
  obtain ⟨B,C,c,n,r,D,Y,hn,h,hp⟩ := w
  have hs : Source S 0 n r β γ B C (pair a y) (G γ (y.val-a.val))
      (eFactor B C c / D) (dFactor C c / D) := by
    have hl : maxRadius (y.val-a.val) ≤ 2*n := by
      have ht := maxRadius_triangle a.val 0 y.val
      rw [maxRadius_symm 0 a.val] at ht
      unfold radiusAt at ha hy
      omega
    exact Or.inr ⟨a,y,rfl,ha.trans hn,hy.trans hn,le_rfl,h.exit_le hl,h.source_le hl⟩
  let f := fun q => F q * Z⁻¹
  have hw : Observes (window S 0 n) f :=
    fun p q he => congrArg (· * Z⁻¹) (hf p q (fun e h => he e (le_trans h hn)))
  have hv (q) : |f q| ≤ 1 := by
    rw [show f q = _ from rfl,abs_mul,abs_of_pos (inv_pos.mpr hz),
      ← div_eq_mul_inv,div_le_iff₀ hz,one_mul]
    exact hF _
  have ht := compare h.gap hu hs h.nonneg h.le h.top f hw hv
  dsimp only [f] at ht
  rw [observe_mul_const,observe_mul_const,← sub_mul,abs_mul,abs_of_pos (inv_pos.mpr hz),
    ← div_eq_mul_inv,div_le_iff₀ hz] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.price_le.trans hp) (G_nonneg h.top.le _)) hz.le)

theorem Certified.finite_spin (w : Certified β γ N δ) (a y : S)
    (ha : radiusAt S 0 a ≤ N) (hy : radiusAt S 0 y ≤ N) :
    |correlation (spinGraph S) (fun _ => β) (pair a y) -
      correlation (spinGraph S) (fun _ => γ) (pair a y)| ≤ G γ (y.val-a.val) * δ := by
  have h := w.finite_tv (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) a y ha hy
    (fun _ => 1) (fun _ _ _ => rfl) zero_le_one (fun _ => abs_one.le)
  have he (t : ℝ) : profile (fun _ : bonds S => 1) t = fun _ => t :=
    funext fun _ => mul_one _
  simpa only [he,mul_one,observe_one] using h

/-- The test includes arbitrary holes, handled separately from the
choice of the profile even at coinciding labels. -/
def pinRaw (S : Finset Site) (j : bonds S → ℝ) (X : Set S) (a y : S)
    (F : Counts (bonds S) → ℝ) :=
  if a ∈ X ∨ y ∈ X then 0 else observe (spinGraph S) j (pair a y) F

def starTest (S : Finset Site) (β : ℝ) (j : bonds S → ℝ) (X : Set S) (a : S)
    (F : Counts (bonds S) → ℝ) :=
  terminalObserve (spinGraph S) j X a (fun _ => (chi β)⁻¹) (fun _ => F)

theorem pin_raw (S : Finset Site) (β : ℝ) (j : bonds S → ℝ) (X : Set S) (a y : S)
    (F : Counts (bonds S) → ℝ) :
    terminalObserve (spinGraph S) j X a (fun z => fixedWeight β 0 y.val z.val) (fun _ => F) =
      (G β y.val)⁻¹ * pinRaw S j X a y F := by
  rw [terminalObserve_eq_sum, sum_eq_single_of_mem y (mem_univ _)]
  · by_cases he : a ∈ X ∨ y ∈ X <;> simp [pinRaw,terminalWeight,fixedWeight,he]
  · intro z _ hz
    have h : z.val ≠ y.val := fun h => hz (Subtype.ext h)
    simp [terminalWeight,fixedWeight,h]

theorem star_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (j : bonds S → ℝ)
    (hj : ∀ f, j f ∈ Set.Icc 0 β) (X : Set S) (a : S)
    (F : Counts (bonds S) → ℝ) (hF : ∀ n, |F n| ≤ Z) :
    |starTest S β j X a F| ≤ Z := by
  have hn (f) := (hj f).1
  have hp := inv_nonneg.mpr (chi_pos hβ hs).le
  exact (terminalObserve_abs (spinGraph S) j X a _ _ hn (fun _ => hp)
    (fun _ => hF)).trans (mul_le_of_le_one_left ((abs_nonneg _).trans (hF 0))
    (chi_row_le hβ hs S j hn (fun f => (hj f).2) X a))

/-- Reductions may fill the entire inner box. -/
structure Inner (S : Finset Site) (m : ℕ) (u : bonds S → ℝ) (X : Set S) : Prop where
  range : ∀ f, u f ∈ Set.Icc 0 1
  holes : X ⊆ hitRegion S 0 m
  support : ∀ f, ¬insideCut S 0 m f → u f = 1

variable {u : bonds S → ℝ} {X : Set S}

theorem Inner.bounded (i : Inner S m u X) (hβ : 0 ≤ β) :
    ∀ f, profile u β f ∈ Set.Icc 0 β :=
  fun f => ⟨mul_nonneg hβ (i.range f).1,mul_le_of_le_one_right hβ (i.range f).2⟩

theorem Inner.twoEnds (i : Inner S m u X) (hβ : 0 ≤ β) (L : ℕ) :
    TwoEnds S 0 m L β (profile u β) (fun _ => β) (profile u β) X ∅ := by
  have ho (f) (hf : ¬ insideCut S 0 m f) : profile u β f = β := by
    rw [profile,i.support f hf,mul_one]
  have hl : profile u β ≤ fun _ => β := fun f => (i.bounded hβ f).2
  exact ⟨⟨fun f => (i.bounded hβ f).1,le_rfl,hl,hl,le_rfl,fun _ _ => rfl,
    fun f hf => ho f (not_le.mpr hf),i.holes,Set.empty_subset _⟩,ho,fun _ _ => rfl⟩

def PinComparison (S : Finset Site) (β : ℝ) (m : ℕ) (y : S) (η : ℝ) : Prop :=
  ∀ u X, Inner S m u X → ∀ a p : S, radiusAt S 0 a ≤ m → p.val = 0 →
    ∀ Z : ℝ, 0 ≤ Z → ∀ F : Counts (bonds S) → ℝ, Observes (insideCut S 0 m) F →
      (∀ n, |F n| ≤ Z) →
      |pinRaw S (profile u β) X a y F -
        correlation (spinGraph S) (fun _ => β) (pair p y) *
          starTest S β (profile u β) X a F| ≤ G β y.val * (Z * η)

theorem pin_comparison {y : Site} (hβ : 0 ≤ β) (hy : 0 < G β y)
    (q : Grid.Comparison β 0 (fixedWeight β 0 y) m m L η) :
    ∀ᶠ S : Finset Site in atTop, ∀ z : S, z.val = y → PinComparison S β m z η := by
  filter_upwards [q] with S hS z hz
  subst y
  intro u X i a p ha hp Z hZ F hf hF
  have h₀ : radiusAt S 0 p ≤ m := by simp [radiusAt,hp]
  have hh (_x : S) : PairObserves (insideCut S 0 m) (outsideCut S 0 L) (fun r _ => F r) :=
    fun r _ r' _ hr _ => hf r r' hr
  have h := hS _ _ _ _ _ (i.twoEnds hβ L) a p ha h₀ Z (fun _ r _ => F r) hh hZ
    (fun _ r _ => hF r)
  have he (d : ℝ) : pinRaw S (fun _ => β) ∅ p z (fun _ => d) =
      correlation (spinGraph S) (fun _ => β) (pair p z) * d := by
    simp [pinRaw,observe_const]
  simp only [Set.union_empty,pin_raw,he] at h
  rw [terminalObserve_const_mul,terminalObserve_const_mul,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr hy),inv_mul_le_iff₀ hy] at h
  exact h

end
end IsingLattice.Temperature
