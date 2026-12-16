import Ising4D.formal.PairCylinder
import Ising4D.formal.Observe
import Ising4D.formal.BondCovariance

/-!
# Cylinder limits for arbitrary lattice coupling profiles

Fix any nonnegative profile on the lattice. The exterior partition
function cancels between numerator and denominator of every tested
current. On H the remaining factorial weights use the actual profile κ,
including zero strengths. The source-independent denominator is at
least one by the all-zero count. Two different profiles and a bounded
joint test are allowed to avoid a product-test restriction.
-/

namespace IsingLattice.Cylinder.Modified
noncomputable section
open IsingCurrent CurrentSwitch Finset Filter
open scoped Topology Classical

variable {S : Finset Site} {H : Finset Edge} {κ ν : Edge → ℝ}

def inside (κ : Edge → ℝ) (H : Finset Edge) : H → ℝ := fun e => κ e.val

def profile (κ : Edge → ℝ) (S : Finset Site) : bonds S → ℝ := fun e => κ (label S e)

def finiteSpin (κ : Edge → ℝ) (A : Bits Site) (S : Finset Site) : ℝ :=
  correlation (graph S) (profile κ S) A

def freeSpin (κ : Edge → ℝ) (A : Bits Site) : ℝ := ⨆ S, finiteSpin κ A S

theorem profile_nonneg (hκ : ∀ e, 0 ≤ κ e) (S : Finset Site) (e : bonds S) :
    0 ≤ profile κ S e := hκ _

theorem finiteSpin_nonneg (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) (S : Finset Site) :
    0 ≤ finiteSpin κ A S :=
  correlation_nonneg _ _ _ (profile_nonneg hκ S)

theorem finiteSpin_le (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) (S : Finset Site) :
    finiteSpin κ A S ≤ 1 :=
  correlation_le_one _ _ _ (profile_nonneg hκ S)

theorem finiteSpin_mono (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) :
    Monotone (finiteSpin κ A) := by
  intro S T hst
  have he : pad (volumeInclusion hst).vertices A = A := by
    funext x
    exact pad_image (volumeInclusion hst).vertices A x
  have hp := (volumeInclusion hst).correlation_le (profile κ S) (profile κ T) A
    (profile_nonneg hκ S) (profile_nonneg hκ T) (fun _ => le_rfl)
  rw [he] at hp
  exact hp

theorem finiteSpin_tendsto (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) :
    Tendsto (finiteSpin κ A) atTop (𝓝 (freeSpin κ A)) :=
  tendsto_atTop_ciSup (finiteSpin_mono hκ A)
    ⟨1,by rintro _ ⟨S,rfl⟩; exact finiteSpin_le hκ A S⟩

theorem freeSpin_nonneg (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) : 0 ≤ freeSpin κ A :=
  ge_of_tendsto (finiteSpin_tendsto hκ A) (Eventually.of_forall (finiteSpin_nonneg hκ A))

theorem freeSpin_le (hκ : ∀ e, 0 ≤ κ e) (A : Bits Site) : freeSpin κ A ≤ 1 :=
  le_of_tendsto (finiteSpin_tendsto hκ A) (Eventually.of_forall (finiteSpin_le hκ A))

theorem freeSpin_zero (hκ : ∀ e, 0 ≤ κ e) : freeSpin κ 0 = 1 :=
  tendsto_nhds_unique (finiteSpin_tendsto hκ 0)
    (tendsto_const_nhds.congr (fun S => (correlation_zero _ _ (profile_nonneg hκ S)).symm))

def outside (κ : Edge → ℝ) (H : Finset Edge) : Edge → ℝ := eraseBonds (· ∈ H) κ

theorem outside_nonneg (hκ : ∀ e, 0 ≤ κ e) (H : Finset Edge) :
    ∀ e, 0 ≤ outside κ H e := eraseBonds_nonneg _ _ hκ

theorem exterior (κ : Edge → ℝ) (h : H ⊆ window S) :
    eraseBonds (· ∈ Set.range (embedding h).edges) (profile κ S) = profile (outside κ H) S := by
  funext e
  simp only [outside,profile,eraseBonds,replaceOn,in_embedding h,Pi.zero_apply]

def raw (κ : Edge → ℝ) (H : Finset Edge) (A : Bits Site)
    (f : Counts H → ℝ) : ℝ :=
  ∑' q, weight (inside κ H) q * freeSpin (outside κ H) (A + (windowGraph H).boundary q) * f q

def tested (κ : Edge → ℝ) (H : Finset Edge) (A : Bits Site)
    (f : Counts H → ℝ) : ℝ :=
  raw κ H A f / raw κ H 0 (fun _ => 1)

def joint (κ ν : Edge → ℝ) (H : Finset Edge) (A B : Bits Site)
    (f : Counts H → Counts H → ℝ) : ℝ :=
  tested κ H A (fun n => tested ν H B (f n))

theorem raw_den_le (hκ : ∀ e, 0 ≤ κ e) (H : Finset Edge) :
    1 ≤ raw κ H 0 (fun _ => 1) := by
  let w (q : Counts H) := weight (inside κ H) q
  let r (q : Counts H) := freeSpin (outside κ H) (0 + (windowGraph H).boundary q)
  have hw (q) : 0 ≤ w q := weight_nonneg (inside κ H) (fun e => hκ e.val) q
  have hs : Summable (fun q => w q * r q * 1) := by
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (hasSum_weight (inside κ H)).summable
    · rw [mul_one]
      exact mul_nonneg (hw q) (freeSpin_nonneg (outside_nonneg hκ H) _)
    · rw [mul_one]
      exact mul_le_of_le_one_right (hw q) (freeSpin_le (outside_nonneg hκ H) _)
  have he : w 0 * r 0 * 1 = 1 := by simp [w,r,freeSpin_zero (outside_nonneg hκ H)]
  conv_lhs => rw [← he]
  exact hs.le_tsum 0 (fun q _ => mul_nonneg (mul_nonneg (hw q) (freeSpin_nonneg (outside_nonneg hκ H) _)) zero_le_one)

theorem raw_tendsto (hκ : ∀ e, 0 ≤ κ e)
    (A : Bits Site) (f : Finset Site → Counts H → ℝ) (g : Counts H → ℝ)
    {M : ℝ} (hf : ∀ S q, |f S q| ≤ M)
    (ht : ∀ q, Tendsto (fun S => f S q) atTop (𝓝 (g q))) :
    Tendsto (fun S => observedRaw (graph S) (profile κ S) A (fun n => f S (readCounts H S n)) /
      Z (graph S) (profile (outside κ H) S) 0) atTop (𝓝 (raw κ H A g)) := by
  let u (S : Finset Site) (q : Counts H) := weight (inside κ H) q *
    finiteSpin (outside κ H) (A + (windowGraph H).boundary q) S * f S q
  have h : Tendsto (fun S => ∑' q, u S q) atTop (𝓝 (raw κ H A g)) := by
    refine tendsto_tsum_of_dominated_convergence (f := u)
      ((hasSum_weight (inside κ H)).summable.mul_right M)
      (fun q => ((finiteSpin_tendsto (outside_nonneg hκ H) _).const_mul _).mul (ht q))
      (Eventually.of_forall fun S q => ?_)
    have hw := weight_nonneg (inside κ H) (fun e => hκ e.val) q
    have hc := finiteSpin_nonneg (outside_nonneg hκ H) (A + (windowGraph H).boundary q) S
    unfold u
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw hc),
      Real.norm_eq_abs]
    exact mul_le_mul (mul_le_of_le_one_right hw (finiteSpin_le (outside_nonneg hκ H) _ S)) (hf S q)
      (abs_nonneg _) hw
  refine h.congr' ?_
  filter_upwards [eventually_window H] with S hs
  have hb := (Restriction.observedRaw_restrict (graph S) (profile κ S) A
    (embedding hs).edges (f S) (hf S)).div_const (Z (graph S) (profile (outside κ H) S) 0)
  rw [exterior κ hs] at hb
  simp_rw [readCounts_eq hs]
  refine (hb.congr_fun (f := _) (g := u S) ?_).tsum_eq
  intro q
  unfold u finiteSpin correlation
  rw [boundary_embedding hs,← mul_div_assoc,div_mul_eq_mul_div]
  rfl

theorem tested_tendsto (hκ : ∀ e, 0 ≤ κ e)
    (A : Bits Site) (f : Finset Site → Counts H → ℝ) (g : Counts H → ℝ)
    {M : ℝ} (hf : ∀ S q, |f S q| ≤ M)
    (ht : ∀ q, Tendsto (fun S => f S q) atTop (𝓝 (g q))) :
    Tendsto (fun S => observe (graph S) (profile κ S) A (fun n => f S (readCounts H S n)))
      atTop (𝓝 (tested κ H A g)) := by
  have hd := raw_tendsto (H := H) hκ 0 (fun _ _ => 1) (fun _ => 1)
    (M := 1) (fun _ _ => le_of_eq abs_one) (fun _ => tendsto_const_nhds)
  refine ((raw_tendsto hκ A f g hf ht).div hd
    (zero_lt_one.trans_le (raw_den_le hκ H)).ne').congr (fun S => ?_)
  simp only [Pi.div_apply]
  rw [observedRaw_one,div_div_div_cancel_right₀ (Z_pos _ _ (profile_nonneg (outside_nonneg hκ H) S)).ne']
  rfl

theorem joint_tendsto (hκ : ∀ e, 0 ≤ κ e) (hν : ∀ e, 0 ≤ ν e)
    (A B : Bits Site)
    (f : Counts H → Counts H → ℝ) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    Tendsto (fun S => pairW (graph S) (profile κ S) (profile ν S) A B
      (fun n m => f (readCounts H S n) (readCounts H S m))) atTop
      (𝓝 (joint κ ν H A B f)) := by
  let L := fun (S : Finset Site) (n : Counts H) =>
    observe (graph S) (profile ν S) B (fun m => f n (readCounts H S m))
  have hl (S n) : |L S n| ≤ M := by
    have hj (e) : 0 ≤ profile ν S e := hν _
    exact (observe_abs_le (graph S) (profile ν S) B hj (fun m => hf n (readCounts H S m))).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans (hf n 0)) (correlation_le_one _ _ _ hj))
  refine (tested_tendsto hκ A L (fun n => tested ν H B (f n)) hl (fun n =>
    tested_tendsto hν B (fun _ => f n) (f n)
      (fun _ => hf n) (fun _ => tendsto_const_nhds))).congr ?_
  intro S
  rw [pairW_iterated _ _ _ _ _ _ (fun _ _ => hf _ _)]
  simp only [L,observe_eq_tsum]

theorem tested_one (hκ : ∀ e, 0 ≤ κ e) (H : Finset Edge) (A : Bits Site) :
    tested κ H A (fun _ => 1) = freeSpin κ A := by
  have ht := tested_tendsto (H := H) hκ A (fun _ _ => 1) (fun _ => 1)
    (M := 1) (fun _ _ => le_of_eq abs_one) (fun _ => tendsto_const_nhds)
  simp only [observe_one] at ht
  exact tendsto_nhds_unique ht (finiteSpin_tendsto hκ A)

theorem tested_project (hκ : ∀ e, 0 ≤ κ e) {K : Finset Edge} (h : H ⊆ K)
    (A : Bits Site) (f : Counts H → ℝ) {M : ℝ} (hf : ∀ n, |f n| ≤ M) :
    tested κ K A (fun n => f (project h n)) = tested κ H A f :=
  tendsto_nhds_unique (tested_tendsto hκ A (fun _ n => f (project h n))
    (fun n => f (project h n)) (fun _ _ => hf _) (fun _ => tendsto_const_nhds))
    (tested_tendsto hκ A (fun _ => f) f (fun _ => hf) (fun _ => tendsto_const_nhds))

theorem joint_project (hκ : ∀ e, 0 ≤ κ e) (hν : ∀ e, 0 ≤ ν e)
    {K : Finset Edge} (h : H ⊆ K) (A B : Bits Site)
    (f : Counts H → Counts H → ℝ) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    joint κ ν K A B (fun n m => f (project h n) (project h m)) =
      joint κ ν H A B f :=
  tendsto_nhds_unique (joint_tendsto hκ hν A B (fun n m => f (project h n) (project h m))
    (fun _ _ => hf _ _)) (joint_tendsto hκ hν A B f hf)

theorem joint_const {β : ℝ} (hβ : 0 ≤ β) (A B : Bits Site)
    (f : Counts H → Counts H → ℝ) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    joint (fun _ => β) (fun _ => β) H A B f = pairTest β H A B f :=
  tendsto_nhds_unique (joint_tendsto (fun _ => hβ) (fun _ => hβ) A B f hf)
    (finitePair_tendsto hβ H A B f hf)

end
end IsingLattice.Cylinder.Modified
