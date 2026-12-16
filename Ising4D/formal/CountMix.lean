import Ising4D.formal.ReadLabel

/-!
# Passing product comparisons to independent colours

The two-colour tests U and F may each couple the colours arbitrarily.
Only their separation into the two spatial sides matters here. We
need a single-current comparison for every bounded product of an
inner test and an exterior test. There is a separate comparison for
moving one root in exterior counts. These are numerical hypotheses,
not consequences of independence of the colours.
-/

namespace IsingCurrent.Detector

noncomputable section

open Finset

variable {E V : Type*} [Fintype E] [Fintype V] [LinearOrder V]
variable (G : Bonds E V) (r : V → ℕ) (J : E → ℝ) (w : ℝ)

/-- The fixed-weight current law for a single colour. -/
def singleDraw (a : V) (F : Counts E → ℝ) : ℝ :=
  ∑ x, w * observe G J (pair a x) F

theorem singleDraw_terminal (a : V) (F : Counts E → ℝ) :
    singleDraw G J w a F = terminalObserve G J ∅ a (fun _ => w) (fun _ => F) := by
  simp [singleDraw,terminalObserve_eq_sum,terminalWeight]

theorem singleDraw_bound (a : V) (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w)
    (F : Counts E → ℝ) {M : ℝ} (hf : ∀ n, |F n| ≤ M) :
    |singleDraw G J w a F| ≤ row G J w a * M := by
  rw [row,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg hw,mul_assoc]
  exact mul_le_mul_of_nonneg_left (observe_abs_le G J (pair a x) hJ hf) hw

theorem singleDraw_le_one (a : V) (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w)
    (ha : row G J w a ≤ 1)
    (F : Counts E → ℝ) (hf : ∀ n, |F n| ≤ 1) :
    |singleDraw G J w a F| ≤ 1 := by
  simpa only [mul_one] using (singleDraw_bound G J w a hJ hw F hf).trans (mul_le_mul_of_nonneg_right ha zero_le_one)

theorem singleDraw_diff (a : V) (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w)
    (ha : row G J w a ≤ 1) (F H : Counts E → ℝ) {M N δ : ℝ}
    (hf : ∀ n, |F n| ≤ M) (hh : ∀ n, |H n| ≤ N) (h : ∀ n, |F n - H n| ≤ δ) :
    |singleDraw G J w a F - singleDraw G J w a H| ≤ δ := by
  have hd : 0 ≤ δ := (abs_nonneg _).trans (h 0)
  have hd' := (singleDraw_bound G J w a hJ hw _ h).trans (mul_le_of_le_one_left hd ha)
  simpa only [singleDraw,observe_sub _ _ _ F H hf hh,mul_sub,sum_sub_distrib] using hd'

private theorem observe_sum (a x : V) (F : V → Counts E → ℝ)
    (h : ∀ y, ∃ M, ∀ n, |F y n| ≤ M) :
    observe G J (pair a x) (fun n => ∑ y, F y n) =
      ∑ y, observe G J (pair a x) (F y) := by
  have hs (y : V) (_ : y ∈ univ) : Summable (fun n => W G J (pair a x) n * F y n) := by
    obtain ⟨_,hy⟩ := h y
    exact summable_observe G J _ _ hy
  simp only [observe_eq_tsum]
  rw [← Summable.tsum_finsetSum hs]
  simp only [mul_sum]

theorem draw_iterated (a b : V) (hJ : ∀ e, 0 ≤ J e)
    (F : Counts E → Counts E → ℝ) {M : ℝ} (hf : ∀ n m, |F n m| ≤ M) :
    draw G J w a b F =
      singleDraw G J w a (fun n => singleDraw G J w b (F n)) := by
  let H := fun y n => w * observe G J (pair b y) (F n)
  have h (y : V) : ∃ M, ∀ n, |H y n| ≤ M := by
    refine ⟨|w| * (correlation G J (pair b y) * M),fun n => ?_⟩
    unfold H
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (observe_abs_le _ _ _ hJ (hf n)) (abs_nonneg _)
  unfold singleDraw draw
  refine sum_congr rfl fun x _ => ?_
  rw [observe_sum G J a x H h,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold H
  rw [observe_const_mul,pairW_observe _ _ _ _ _ _ hf]
  ring

/-- Absolute error for separated products in one colour. -/
def OneMix (a : V) (s N : ℕ) (δ : ℝ) : Prop :=
  ∀ U F : Counts E → ℝ, Observes (inside G r s) U → Observes (outside G r N) F →
    (∀ n, |U n| ≤ 1) → (∀ n, |F n| ≤ 1) →
    |singleDraw G J w a (fun n => U n * F n) -
      singleDraw G J w a U * singleDraw G J w a F| ≤ δ

def OneMove (a c : V) (N : ℕ) (δ : ℝ) : Prop :=
  ∀ F : Counts E → ℝ, Observes (outside G r N) F → (∀ n, |F n| ≤ 1) →
    |singleDraw G J w a F - singleDraw G J w c F| ≤ δ

/-- Product comparison for tests of the two restricted colours. -/
def PairMix (a b : V) (s N : ℕ) (δ : ℝ) : Prop :=
  ∀ U F : Counts E → Counts E → ℝ, Uses (inside G r s) U → Uses (outside G r N) F →
    (∀ n m, |U n m| ≤ 1) → (∀ n m, |F n m| ≤ 1) →
    |draw G J w a b (fun n m => U n m * F n m) -
      draw G J w a b U * draw G J w a b F| ≤ δ

def PairMove (a b c d : V) (N : ℕ) (δ : ℝ) : Prop :=
  ∀ F : Counts E → Counts E → ℝ, Uses (outside G r N) F → (∀ n m, |F n m| ≤ 1) →
    |draw G J w a b F - draw G J w c d F| ≤ δ

omit [Fintype E] [Fintype V] [LinearOrder V] in
theorem Uses.slice {I : E → Prop} {F : Counts E → Counts E → ℝ} (h : Uses I F)
    (n : Counts E) : Observes I (F n) :=
  fun m m' hm => h n m n m' (fun _ _ => rfl) hm

theorem Uses.average (a : V) {I : E → Prop} {F : Counts E → Counts E → ℝ}
    (h : Uses I F) : Observes I (fun n => singleDraw G J w a (F n)) := by
  intro n n' hn
  apply congrArg (singleDraw G J w a)
  exact funext fun m => h n m n' m hn (fun _ _ => rfl)

/-- The product property is needed only separately for each colour.
First fix all counts of the first current. Then average the two new
tests in the second current separately. -/
theorem pair_mix (a b : V) (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w)
    (ha : row G J w a ≤ 1) (hb : row G J w b ≤ 1)
    {s N : ℕ} {δ ε : ℝ}
    (h₁ : OneMix G r J w a s N δ) (h₂ : OneMix G r J w b s N ε) :
    PairMix G r J w a b s N (δ+ε) := by
  intro U F hu hf bu bf
  have huf (n m) : |U n m * F n m| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (bu n m) (abs_nonneg _) (bf n m)
  let u := fun n => singleDraw G J w b (U n)
  let f := fun n => singleDraw G J w b (F n)
  let g := fun n => singleDraw G J w b (fun m => U n m * F n m)
  have hu' (n) : |u n| ≤ 1 := singleDraw_le_one _ _ _ _ hJ hw hb (U n) (bu n)
  have hf' (n) : |f n| ≤ 1 := singleDraw_le_one _ _ _ _ hJ hw hb (F n) (bf n)
  have hg (n) : |g n| ≤ 1 := singleDraw_le_one _ _ _ _ hJ hw hb _ (huf n)
  have hp (n) : |u n * f n| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (hu' n) (abs_nonneg _) (hf' n)
  have h := singleDraw_diff G J w a hJ hw ha g (fun n => u n * f n) hg hp
    (fun n => h₂ _ _ (hu.slice n) (hf.slice n) (bu n) (bf n))
  have h' := h₁ u f (Uses.average G J w b hu) (Uses.average G J w b hf) hu' hf'
  rw [draw_iterated G J w a b hJ _ huf,draw_iterated G J w a b hJ U bu,
    draw_iterated G J w a b hJ F bf,add_comm δ]
  exact (abs_sub_le _ _ _).trans (add_le_add h h')

theorem pair_move (a b c d : V) (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w)
    (ha : row G J w a ≤ 1) (hb : row G J w b ≤ 1) (hd : row G J w d ≤ 1)
    {N : ℕ} {δ ε : ℝ}
    (h₁ : OneMove G r J w a c N δ) (h₂ : OneMove G r J w b d N ε) :
    PairMove G r J w a b c d N (δ+ε) := by
  intro F hf bf
  let u := fun n => singleDraw G J w b (F n)
  let v := fun n => singleDraw G J w d (F n)
  have hu (n) : |u n| ≤ 1 := singleDraw_le_one _ _ _ _ hJ hw hb (F n) (bf n)
  have hv (n) : |v n| ≤ 1 := singleDraw_le_one _ _ _ _ hJ hw hd (F n) (bf n)
  have h := singleDraw_diff G J w a hJ hw ha u v hu hv
    (fun n => h₂ _ (hf.slice n) (bf n))
  have h' := h₁ v (Uses.average G J w d hf) hv
  rw [draw_iterated G J w a b hJ F bf,draw_iterated G J w c d hJ F bf,add_comm δ]
  exact (abs_sub_le _ _ _).trans (add_le_add h h')




/-- The full spin law on the additive group supplies the row bound for
embedded free boxes with the external normalisation left unchanged. -/
theorem row_le_one {Γ : Type*} [AddCommGroup Γ] (ι : V ↪ Γ) {π : Γ → ℝ}
    (hπ : HasSum π 1) (hp : ∀ v, 0 ≤ π v)
    (hleg : ∀ a x, w * correlation G J (pair a x) ≤ π (ι x - ι a)) (a : V) :
    row G J w a ≤ 1 :=
  (sum_le_sum (fun x _ => hleg a x)).trans (Endpoint.translated_mass ι hπ hp a)

/-- Single-colour product comparison with a reference exterior root z.
For the full lattice z can be chosen as the origin. -/
def OneProduct (a z : V) (s N : ℕ) (δ : ℝ) : Prop :=
  ∀ U F : Counts E → ℝ, Observes (inside G r s) U → Observes (outside G r N) F →
    (∀ n, |U n| ≤ 1) → (∀ n, |F n| ≤ 1) →
    |singleDraw G J w a (fun n => U n * F n) -
      singleDraw G J w a U * singleDraw G J w z F| ≤ δ

/-- The missing finite row mass enters explicitly. -/
theorem OneProduct.toMove {a z : V} (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w)
    (ha : row G J w a ≤ 1) (hz : row G J w z ≤ 1)
    {s N : ℕ} {δ : ℝ} (h : OneProduct G r J w a z s N δ) :
    OneMove G r J w a z N (δ + (1-row G J w a)) := by
  intro F ho hf
  have hc := h (fun _ => 1) F (fun _ _ _ => rfl) ho (fun _ => le_of_eq abs_one) hf
  have hrow : singleDraw G J w a (fun _ => 1) = row G J w a := by
    simp only [singleDraw,row,observe_one]
  simp only [hrow,one_mul] at hc
  apply (abs_sub_le _ _ _).trans
  refine add_le_add hc ?_
  rw [← sub_one_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr ha),neg_sub]
  exact mul_le_of_le_one_right (sub_nonneg.mpr ha) (singleDraw_le_one _ _ _ _ hJ hw hz F hf)

theorem OneProduct.toMix {a z : V} (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w)
    (ha : row G J w a ≤ 1) (hz : row G J w z ≤ 1)
    {s N : ℕ} {δ : ℝ} (h : OneProduct G r J w a z s N δ) :
    OneMix G r J w a s N (δ + (δ + (1-row G J w a))) := by
  intro U F hu hf bu bf
  have hc := h U F hu hf bu bf
  have hm := OneProduct.toMove G r J w hJ hw ha hz h F hf bf
  apply (abs_sub_le _ _ _).trans
  refine add_le_add hc ?_
  rw [← mul_sub,abs_mul,abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (singleDraw_le_one _ _ _ _ hJ hw ha U bu)).trans hm

theorem OneMove.via {a c z : V} {N : ℕ} {δ ε : ℝ}
    (ha : OneMove G r J w a z N δ) (hc : OneMove G r J w c z N ε) :
    OneMove G r J w a c N (δ+ε) := by
  intro F ho hf
  have h := hc F ho hf
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ _ _).trans (add_le_add (ha F ho hf) h)

end
end IsingCurrent.Detector
