import Ising4D.formal.WeakCollar
import Ising4D.formal.FreeDisconnection
import Mathlib.Tactic.Abel

/-!
# A softened collar on an actual finite subset of the four-dimensional lattice

The local graph may have arbitrary bond reductions. Only the two-point
function of the homogeneous free lattice occurs in the shell estimate.
The quantitative corollary takes explicit radial upper bounds as inputs.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset
open scoped Classical

/-- The maximum norm used for boxes in the paper. -/
def maxRadius (x : Site) : ℕ := univ.sup fun i => (x i).natAbs

theorem maxRadius_le {x : Site} {r : ℕ} :
    maxRadius x ≤ r ↔ x ∈ box r := by
  rw [maxRadius, Finset.sup_le_iff, mem_box]
  simp only [mem_univ, forall_true_left]
  constructor
  · intro h i
    have := h i
    omega
  · intro h i
    have := h i
    omega

theorem maxRadius_le_l1 (x : Site) : maxRadius x ≤ l1 x :=
  maxRadius_le.mpr (self_mem_box x)

@[simp] theorem maxRadius_zero : maxRadius 0 = 0 :=
  Nat.eq_zero_of_le_zero (maxRadius_le.mpr (zero_mem_box _))

@[simp] theorem maxRadius_neg (x : Site) : maxRadius (-x) = maxRadius x := by
  simp [maxRadius]

theorem maxRadius_add_le (x y : Site) :
    maxRadius (x+y) ≤ maxRadius x + maxRadius y := by
  apply maxRadius_le.mpr
  apply mem_box.mpr
  intro i
  have hx := mem_box.mp (maxRadius_le.mp (le_refl (maxRadius x))) i
  have hy := mem_box.mp (maxRadius_le.mp (le_refl (maxRadius y))) i
  simp only [Pi.add_apply]
  omega

theorem maxRadius_triangle (x y z : Site) :
    maxRadius (z-x) ≤ maxRadius (y-x) + maxRadius (z-y) := by
  have h := maxRadius_add_le (y-x) (z-y)
  rwa [show y-x+(z-y) = z-x by abel] at h

theorem maxRadius_symm (x y : Site) : maxRadius (x-y) = maxRadius (y-x) := by
  rw [← neg_sub x y, maxRadius_neg]

theorem box_card (r : ℕ) : (box r).card = (2*r+1)^4 := by
  rw [box, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

variable {S : Finset Site}

def spinRadius (S : Finset Site) (u : S) : ℕ := maxRadius u.val

def spinDistance (S : Finset Site) (x u : S) : ℕ := maxRadius (u.val-x.val)

theorem spinDistance_height (S : Finset Site) (x : S) :
    Detector.Height (spinGraph S) (spinDistance S x) := by
  intro e
  let a := e.val.1
  let b := e.val.2
  have he : l1 (b-a) = 1 := (nearest _ _).mpr (Or.inl (mem_bonds.mp e.property).2)
  have hu := (maxRadius_le_l1 (b-a)).trans_eq he
  have hv : maxRadius (a-b) ≤ 1 := by rwa [maxRadius_symm]
  change maxRadius (a-x.val) ≤ maxRadius (b-x.val) + 1 ∧
    maxRadius (b-x.val) ≤ maxRadius (a-x.val) + 1
  exact ⟨(maxRadius_triangle _ b _).trans (Nat.add_le_add_left hv _),
    (maxRadius_triangle _ a _).trans (Nat.add_le_add_left hu _)⟩

theorem spinRadius_height (S : Finset Site) :
    Detector.Height (spinGraph S) (spinRadius S) := by
  intro e
  let a := e.val.1
  let b := e.val.2
  have he : l1 (b-a) = 1 := (nearest _ _).mpr (Or.inl (mem_bonds.mp e.property).2)
  have hu := (maxRadius_le_l1 (b-a)).trans_eq he
  have hv : maxRadius (a-b) ≤ 1 := by rwa [maxRadius_symm]
  change maxRadius a ≤ maxRadius b + 1 ∧ maxRadius b ≤ maxRadius a + 1
  simpa only [sub_zero] using And.intro
    ((maxRadius_triangle 0 b a).trans (Nat.add_le_add_left hv _))
    ((maxRadius_triangle 0 a b).trans (Nat.add_le_add_left hu _))

theorem spin_radial (S : Finset Site) :
    RadialHeights (spinGraph S) (spinRadius S) (spinDistance S) := by
  refine ⟨spinDistance_height S, fun z => ?_, fun z v => ?_⟩
  · simp [spinDistance]
  · unfold spinRadius spinDistance
    have h := maxRadius_triangle 0 v.val z.val
    rw [sub_zero, sub_zero, maxRadius_symm z.val v.val] at h
    exact ⟨h, by simpa using maxRadius_triangle 0 z.val v.val⟩

/-- Crude volume bounds suffice even for the collar's single shell. -/
theorem card_in_box (P : Finset S) (x : Site) (R : ℕ)
    (hp : ∀ z ∈ P, maxRadius (z.val-x) ≤ R) : P.card ≤ (2*R+1)^4 := by
  let f : S ↪ Site := ⟨fun z => z.val-x, fun _ _ h => Subtype.ext (sub_left_injective h)⟩
  have h : P.map f ⊆ box R := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
    exact maxRadius_le.mp (hp z hz)
  rw [← box_card, ← card_map (f := f) (s := P)]
  exact card_le_card h

theorem spin_level_card (S : Finset Site) (x : S) (R : ℕ) :
    (heightLevel (spinDistance S x) R).card ≤ (2*R+1)^4 := by
  apply card_in_box _ x.val
  intro z hz
  exact (mem_filter.mp hz).2.le

theorem spin_band_card (S : Finset Site) (r R : ℕ) :
    (heightBand (spinRadius S) r R).card ≤ (2*R+1)^4 := by
  apply card_in_box _ 0
  intro z hz
  rw [sub_zero]
  exact (mem_filter.mp hz).2.2

theorem spin_level_origin_card (S : Finset Site) (R : ℕ) :
    (heightLevel (spinRadius S) R).card ≤ (2*R+1)^4 := by
  apply card_in_box _ 0
  intro z hz
  rw [sub_zero]
  exact (mem_filter.mp hz).2.le


theorem spin_corr_le (S : Finset Site) (j : bonds S → ℝ) (β : ℝ)
    (hj : ∀ e, 0 ≤ j e) (hβ : 0 ≤ β) (hub : ∀ e, j e ≤ β) (a y : S) :
    correlation (spinGraph S) j (pair a y) ≤ G β (y.val-a.val) := by
  have h := correlation_mono_strengths (spinGraph S) (fun _ => β) j (pair a y) hj hub
  rw [← finiteCorr_embed_pair] at h
  exact h.trans (finiteCorr_pair_le S hβ le_rfl _ _)

/-- No infrared or decay assumption. The shell sum is over vertices of
the actual finite volume. Its two factors are homogeneous free-lattice
functions, at different couplings. -/
theorem lattice_collar (S : Finset Site) (j : bonds S → ℝ)
    (β : ℝ) (U : Finset S) (s : ℝ) (R : ℕ) (a y : S)
    (hj : ∀ e, 0 ≤ j e) (hβ : 0 ≤ β) (hub : ∀ e, j e ≤ β) (hs : 0 ≤ s)
    (hy : R ≤ spinDistance S a y)
    (hU : ∀ z, spinDistance S a z ≤ R → z ∈ U) :
    correlation (spinGraph S) (soften j (windowCost (spinGraph S) U s)) (pair a y) ≤
      ∑ z ∈ heightLevel (spinDistance S a) R,
        G (Real.exp (-s) * β) (z.val-a.val) * G β (y.val-z.val) := by
  apply (weak_collar (spinGraph S) j U s (spinDistance S a) R a y hj hs
    (spinDistance_height S a) (by simp [spinDistance]) hy hU).trans
  apply sum_le_sum
  intro z _
  have hg := mul_nonneg (Real.exp_pos (-s)).le hβ
  exact mul_le_mul
    (spin_corr_le S _ _ (soften_nonneg _ hj) hg
      (fun e => mul_le_mul_of_nonneg_left (hub e) (Real.exp_pos _).le) a z)
    (spin_corr_le S _ _ hj hβ hub z y) (correlation_nonneg _ _ _ hj) (G_nonneg hg _)

/-- Finite pointwise inputs. The first includes the diagonal. -/
def InfraredMajorant (β C : ℝ) : Prop :=
  ∀ v, G β v * (1 + (maxRadius v : ℝ))^2 ≤ C

def ShellMajorant (β : ℝ) (R : ℕ) (B : ℝ) : Prop :=
  ∀ v, maxRadius v = R → G β v ≤ B

/-- The far leg keeps the full a-y decay provided the mark is no more
than halfway to y. -/
theorem infrared_far_leg {β C : ℝ} (hβ : 0 ≤ β) (hC : InfraredMajorant β C)
    (a z y : Site) (hz : 2 * maxRadius (z-a) ≤ maxRadius (y-a)) :
    G β (y-z) * (1 + (maxRadius (y-a) : ℝ))^2 ≤ 4 * C := by
  have hd := maxRadius_triangle a z y
  have h : maxRadius (y-a) ≤ 2 * maxRadius (y-z) := by omega
  have h' : (maxRadius (y-a) : ℝ) ≤ 2 * (maxRadius (y-z) : ℝ) := by exact_mod_cast h
  have hh : 1 + (maxRadius (y-a) : ℝ) ≤ 2 * (1 + (maxRadius (y-z) : ℝ)) := by
    linarith only [h']
  calc
    _ ≤ G β (y-z) * (2 * (1 + (maxRadius (y-z) : ℝ)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (G_nonneg hβ _)
    _ = 4 * (G β (y-z) * (1 + (maxRadius (y-z) : ℝ))^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC _) (by norm_num)

/-- Quantitative finite version of (weakcollar). The shell majorant is
needed at the uniformly softened coupling. Multiplication by the square
of the original distance makes the retained decay explicit. -/
theorem lattice_collar_bound (S : Finset Site) (j : bonds S → ℝ)
    (β : ℝ) (U : Finset S) (s : ℝ) (R : ℕ) (a y : S)
    (hj : ∀ e, 0 ≤ j e) (hβ : 0 ≤ β) (hub : ∀ e, j e ≤ β) (hs : 0 ≤ s)
    (hy : 2*R ≤ spinDistance S a y)
    (hU : ∀ z, spinDistance S a z ≤ R → z ∈ U)
    {C B : ℝ} (hC : InfraredMajorant β C) (hc : 0 ≤ C)
    (hB : ShellMajorant (Real.exp (-s) * β) R B) (hb : 0 ≤ B) :
    correlation (spinGraph S) (soften j (windowCost (spinGraph S) U s)) (pair a y) *
      (1 + (spinDistance S a y : ℝ))^2 ≤ (2 * (R : ℝ) + 1)^4 * (B * (4 * C)) := by
  let A := heightLevel (spinDistance S a) R
  have hR : R ≤ spinDistance S a y := by omega
  apply (mul_le_mul_of_nonneg_right (lattice_collar S j β U s R a y hj hβ hub hs hR hU)
    (sq_nonneg _)).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _z ∈ A, B * (4 * C) := by
      apply sum_le_sum
      intro z hz
      have hz' : maxRadius (z.val-a.val) = R := (mem_filter.mp hz).2
      have hzy : 2 * maxRadius (z.val-a.val) ≤ maxRadius (y.val-a.val) := by
        rw [hz']
        exact hy
      rw [mul_assoc]
      exact mul_le_mul (hB _ hz') (infrared_far_leg hβ hC a.val z.val y.val hzy)
        (mul_nonneg (G_nonneg hβ _) (sq_nonneg _)) hb
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hA : (A.card : ℝ) ≤ (2 * (R : ℝ) + 1)^4 := by
        exact_mod_cast spin_level_card S a R
      exact mul_le_mul_of_nonneg_right hA (by positivity)

end
end IsingLattice
