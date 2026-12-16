import Ising4D.formal.ChargeTransport
import Ising4D.formal.ChargeSum
import Ising4D.formal.PalmDetector

/-!
# The capped exterior test and the actual site charge

Use a common deterministic set of admissible positions for both
ordered halves and for the cutoff. One local price bound is required
for arbitrary pre-existing holes at each admissible displacement.
Only the exterior visit test is capped.
-/

namespace IsingLattice.Charges

open Finset Filter IsingCurrent Depleted Loss
open scoped Classical
noncomputable section

variable {β δ M C : ℝ} {a : Site} {r : ℕ}
  {V : Set Site → ℝ} {K A : Finset Site}

/-- Pointwise local upper price. The integration factor and the
uniform additive price error are included in V. -/
def ChargeUpper (β : ℝ) (x : Site) (r : ℕ) (V : Set Site → ℝ) : Prop :=
  ∀ F : Set Site, 0 ∉ F → addCost β x F 0 ≤ G β x * V (F ∩ ↑(box r))

def localPrice (V : Set Site → ℝ) (r : ℕ) (P : Finset Site) : ℝ :=
  V (earlier 0 P ∩ ↑(box r))

def priceMean (β : ℝ) (V : Set Site → ℝ) (r : ℕ) : ℝ :=
  mean (palmLaw β 0) (localPrice V r)

def testWindow (A : Finset Site) (r : ℕ) (z : Site) : Set Site :=
  if z ∈ A then shift z '' (↑(box r) : Set Site) else ∅

def clipped (A : Finset Site) (r : ℕ) (V : Set Site → ℝ) : Price :=
  fun P z => if z ∈ A then min 1 (localPrice V r ((shiftCluster z).symm P)) else 1

theorem priceMean_nonneg (hβ : 0 ≤ β) (hV : ∀ F, 0 ≤ V F) (r : ℕ) :
    0 ≤ priceMean β V r :=
  tsum_nonneg fun _ => mul_nonneg (palmLaw_nonneg hβ _ _) (hV _)

theorem localPrice_inner (V : Set Site → ℝ) (r : ℕ) (P : Finset Site) :
    localPrice V r (box r ∩ P) = localPrice V r P := by
  unfold localPrice
  congr 1
  ext z
  simp only [Set.mem_inter_iff,mem_earlier,mem_inter,mem_coe]
  tauto

theorem clipped_bounds (A : Finset Site) (r : ℕ) (hV : ∀ F, 0 ≤ V F) (P : Finset Site) (z : Site) :
    0 ≤ clipped A r V P z ∧ clipped A r V P z ≤ 1 := by
  unfold clipped
  split
  · exact ⟨le_min zero_le_one (hV _),min_le_left _ _⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem shift_addCost (hβ : 0 ≤ β) (hs : Summable (G β))
    (a z : Site) (F : Set Site) :
    addCost β a F z = addCost β (a-z) ((shift z) ⁻¹' F) 0 := by
  have hF : shift z '' ((shift z) ⁻¹' F) = F :=
    Set.image_preimage_eq _ (Equiv.addRight z).surjective
  have hi : shift z '' insert 0 ((shift z) ⁻¹' F) = insert z F := by
    rw [Set.image_insert_eq,hF,shift_apply,zero_add]
  have h₀ := freeRow_shift hβ hs (a-z) z ((shift z) ⁻¹' F)
  have h₁ := freeRow_shift hβ hs (a-z) z (insert 0 ((shift z) ⁻¹' F))
  rw [sub_add_cancel,hF] at h₀
  rw [sub_add_cancel,hi] at h₁
  rw [addCost,addCost,h₀,h₁]

theorem local_preimage {z : Site} {P : Finset Site} {F : Set Site}
    (hz : z ∈ A)
    (he : F ∩ testWindow A r z = earlier z P ∩ testWindow A r z) :
    ((shift z) ⁻¹' F) ∩ ↑(box r) = earlier 0 ((shiftCluster z).symm P) ∩ ↑(box r) := by
  have hp := earlier_shift ((shiftCluster z).symm P) 0 z
  rw [zero_add,Equiv.apply_symm_apply] at hp
  rw [testWindow,if_pos hz,hp] at he
  have hh := congrArg (fun S : Set Site => (shift z) ⁻¹' S) he
  simpa only [Set.preimage_inter,Set.preimage_image_eq _ (shift z).injective] using hh

/-- Local upper prices on A, and the one-hole bound elsewhere, imply
a single graph-uniform envelope in the original coordinates. -/
theorem clipped_envelope (hβ : 0 ≤ β) (hs : Summable (G β))
    (hV : ∀ F, 0 ≤ V F) (hu : ∀ z ∈ A, ChargeUpper β (a-z) r V) :
    Envelope β a (testWindow A r) (clipped A r V) := by
  refine ⟨clipped_bounds A r hV,?_⟩
  intro P z _ F hf he
  have h := (addCost_bounds hβ hs a z F).2
  by_cases hz : z ∈ A
  · have h0 : 0 ∉ (shift z) ⁻¹' F := by simpa [Set.mem_preimage] using hf
    have ht := hu z hz _ h0
    rw [local_preimage hz he,← shift_addCost hβ hs,← G_neg hβ (a-z),neg_sub] at ht
    rw [clipped,if_pos hz]
    rcases le_total 1 (localPrice V r ((shiftCluster z).symm P)) with hl|hl
    · rwa [min_eq_left hl,mul_one]
    · rw [min_eq_right hl]
      exact ht
  · rwa [clipped,if_neg hz,mul_one]

theorem visits_exterior {E : Finset Site} (he : ∀ z ∈ K, -z ∈ E)
    (β : ℝ) (a : Site) (P : Finset Site) :
    visits β a K (E ∩ P) = visits β a K P := by
  rw [visits,visits]
  exact sum_congr rfl fun z hz => by simp [member,he z hz]

/-- Quantitative bounded product consequence of the joint split. -/
theorem split_product {α X Y : Type*} (W : PalmWeights α) {p : α → X} {q : α → Y}
    (h : W.Split p q δ) {f : X → ℝ} {g : Y → ℝ}
    (hM : 0 < M) (hC : 0 < C) (hf : ∀ x, |f x| ≤ M) (hg : ∀ y, |g y| ≤ C) :
    W.avg (fun i => g (q i) * f (p i)) ≤
      W.avg (fun i => f (p i)) * W.avg (fun i => g (q i)) + (M*C)*δ := by
  let t := (M*C)⁻¹
  have ht : 0 < t := inv_pos.mpr (mul_pos hM hC)
  let J := fun x y => t*(f x*g y)
  have hJ (x y) : |J x y| ≤ 1 := by
    rw [show J x y = t * (f x*g y) by rfl,abs_mul,abs_mul,abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hf x) (hg y) (abs_nonneg _) hM.le)
      ht.le).trans_eq ?_
    exact inv_mul_cancel₀ (mul_pos hM hC).ne'
  have hh := (abs_le.mp (h J hJ)).2
  have he (i : α) : W.avg (fun j => J (p i) (q j)) =
      t * (W.avg (fun j => g (q j)) * f (p i)) := by
    simp only [J,W.avg_mul]
    rw [mul_comm (f _)]
  simp_rw [he] at hh
  have hp : W.avg (fun i => J (p i) (q i)) =
      t * W.avg (fun i => g (q i) * f (p i)) := by
    rw [← W.avg_mul]
    exact congrArg W.avg (funext fun i => by simp [J,mul_comm (f _)])
  rw [hp,W.avg_mul,W.avg_mul,← mul_sub] at hh
  rw [inv_mul_le_iff₀ (mul_pos hM hC)] at hh
  linarith only [hh]

/-- The single-current counts and detector inputs use the actual
lattice current windows and the two full weighted terminals. -/
theorem price_split (hβ : 0 ≤ β) (hs : Summable (G β)) (r l m : ℕ) (E : Finset Site)
    {ε η : ℝ}
    (hm : ∀ᶠ D : Finset Site in atTop, Cylinder.ArmTV hβ hs D (box l) (box m) δ)
    (hi : ∀ᶠ D : Finset Site in atTop,
      (Cylinder.armsWeights hβ hs 0 D).failure (Cylinder.innerMiss D (box r) (box l)) ≤ ε)
    (ho : ∀ᶠ D : Finset Site in atTop,
      (Cylinder.armsWeights hβ hs 0 D).failure (Cylinder.outerExtra D (box m) E) ≤ η) :
    (Cylinder.palmWeights hβ hs 0).Split (fun P => box r ∩ P)
      (fun P => E ∩ P) (2*δ+4*(ε+η)) := by
  rw [two_mul]
  exact Cylinder.split_component hβ hs _ _ _ _ (zero_mem_box m) hm hi ho

theorem price_cov (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site)
    (hM : 0 < M) (hC : 0 < C) (hv : ∀ F, |V F| ≤ M)
    {E : Finset Site} (he : ∀ z ∈ K, -z ∈ E)
    (hm : (Cylinder.palmWeights hβ hs 0).Split (fun P => box r ∩ P) (fun P => E ∩ P) δ) :
    mean (palmLaw β 0) (fun P => min (visits β a K P) C * localPrice V r P) ≤
      priceMean β V r * mean (palmLaw β 0) (fun P => min (visits β a K P) C) + (M*C)*δ := by
  have hV (P) : |localPrice V r P| ≤ M := hv _
  have hY (P) : |min (visits β a K P) C| ≤ C := by
    rw [abs_of_nonneg (le_min (visits_bounds hβ hs _ _ _).1 hC.le)]
    exact min_le_right _ _
  have h := split_product _ hm hM hC hV hY
  simp only [localPrice_inner,visits_exterior he] at h
  exact h

/-- Error after cap removal, including the exceptional ranges. -/
def scoreError (β M C δ d : ℝ) : ℝ :=
  M*C*δ + M/C*(6*infiniteBubble β^2) + 2*d

/-- All ranges share one admissible set A. Only the intersection with
the tested range is used in the pole sum. -/
theorem mixed_score (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site)
    (hM : 0 < M) (hC : 0 < C) (hv : ∀ F, 0 ≤ V F ∧ V F ≤ M)
    {E : Finset Site} (he : ∀ z ∈ A, -z ∈ E)
    (hm : (Cylinder.palmWeights hβ hs 0).Split (fun P => box r ∩ P) (fun P => E ∩ P) δ)
    {d : ℝ} (hd : ∀ T : Finset Site, Disjoint T A → poles β a T ≤ d)
    (H : Set Site) :
    meanScore β 0 a (clipped A r V) H ≤
      2 * priceMean β V r * poles β a (onSet H A) + scoreError β M C δ d := by
  let T := onSet H A
  have ht (z) (hz : z ∈ T) : z ∈ A ∧ z ∈ H := mem_filter.mp hz
  have hf (F) : |V F| ≤ M := by rw [abs_of_nonneg (hv F).1]; exact (hv F).2
  have hc := price_cov hβ hs a hM hC hf (K := T) (fun z hz => he _ (ht z hz).1) hm
  have hh (z) (hz : z ∈ T) (P) (_ : z ∈ P) :
      clipped A r V P z ≤ localPrice V r ((shiftCluster z).symm P) := by
    rw [clipped,if_pos (ht z hz).1]
    exact min_le_right _ _
  have hb (S : Finset Site) (hsub : ↑S ⊆ H \ ↑T) : poles β a S ≤ d := by
    refine hd S (disjoint_left.mpr fun z hz hza => ?_)
    exact (hsub hz).2 (mem_filter.mpr ⟨hza,(hsub hz).1⟩)
  have h := score_budget hβ hs a (clipped_bounds A r (fun F => (hv F).1)) H T
    (fun z hz => (ht z hz).2) (fun P => show |localPrice V r P| ≤ M from hf _) hh hb hC
    (priceMean_nonneg hβ (fun F => (hv F).1) r) hc
  unfold scoreError
  simpa only [add_assoc] using h

end
end IsingLattice.Charges
