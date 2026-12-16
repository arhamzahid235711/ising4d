import Ising4D.formal.FreeLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Reindexing the bond derivative on ℤ⁴

A positive bond direction carries two assignments of the external spins.
The changes of variables below turn these into positive and negative
directions of an endpoint test. The variable of the test is always X - Y.
All infinite sums used in the reindexing have summability proofs.

The first part works with a four-point kernel. The product of the two
unrestricted spin correlations supplies a summable majorant. The
application to the Ising disconnection kernel is separate.
-/

namespace IsingLattice.Endpoint

noncomputable section
open Finset

abbrev Kernel := Site → Site → Site → Site → ℝ

/-- The sum over all eight signed directions, before division by eight. -/
def directions (F : Site → ℝ) : ℝ :=
  ∑ i : Fin 4, (F (step i) + F (-step i))

/-- A displacement test, before summing either endpoint. -/
def tested (K : Kernel) (φ : Site → ℝ) (e : Site) (p : Site × Site) : ℝ :=
  φ (p.1 - p.2) * K 0 p.1 e p.2

def testMass (K : Kernel) (φ : Site → ℝ) (e : Site) : ℝ :=
  ∑' p, tested K φ e p

/-- Matrix entry of the sitewise derivative, summing all bonds once. -/
def siteResponse (K : Kernel) (v : Site) : ℝ :=
  ∑' a : Site, ∑ i : Fin 4, (K a 0 (a + step i) v + K a v (a + step i) 0)

/-- For a bond starting at a and a tested site v, the two changes of
variables use d equal to the positive direction or to zero. -/
def endpointEquiv (d : Site) : (Site × Site) ≃ (Site × Site) where
  toFun p := (p.1 - (p.2 + d), -(p.2 + d))
  invFun p := (p.1 - p.2, -p.2 - d)
  left_inv p := by ext <;> simp; abel
  right_inv p := by ext <;> simp

theorem endpointEquiv_diff (d : Site) (p : Site × Site) :
    (endpointEquiv d p).1 - (endpointEquiv d p).2 = p.1 := by
  simp [endpointEquiv]
  abel

/-- The pointed kernel has already been translated to its first root.
No coordinate-rotation or reflection invariance is needed. -/
theorem two_assignments (K : Kernel) (φ : Site → ℝ)
    (ht : ∀ a x b y, K a x b y = K 0 (x-a) (b-a) (y-a))
    (hs : ∀ a x b y, K a x b y = K b y a x) (v a e : Site) :
    φ v * (K a 0 (a+e) v + K a v (a+e) 0) =
      tested K φ e (endpointEquiv 0 (v,a)) +
      tested K φ (-e) (endpointEquiv e (v,a)) := by
  rw [tested, tested, endpointEquiv_diff, endpointEquiv_diff, hs a 0,
    ht (a+e) v, ht a v]
  simp only [endpointEquiv, Equiv.coe_fn_mk, add_zero, zero_sub,
    add_sub_cancel_left, sub_add_cancel_left, mul_add]
  rw [add_comm]

/-- Summability before summing even one of the lattice variables. -/
theorem tested_bonds_summable (K : Kernel) (φ : Site → ℝ)
    (ht : ∀ a x b y, K a x b y = K 0 (x-a) (b-a) (y-a))
    (hs : ∀ a x b y, K a x b y = K b y a x)
    (hw : ∀ e, Summable (tested K φ e)) :
    Summable (fun p : Site × Site => φ p.1 * ∑ i : Fin 4,
      (K p.2 0 (p.2+step i) p.1 + K p.2 p.1 (p.2+step i) 0)) := by
  simp only [mul_sum, two_assignments K φ ht hs]
  apply summable_sum
  intro i _
  exact ((endpointEquiv 0).summable_iff.mpr (hw (step i))).add
    ((endpointEquiv (step i)).summable_iff.mpr (hw (-step i)))

theorem tested_site_summable (K : Kernel) (φ : Site → ℝ)
    (ht : ∀ a x b y, K a x b y = K 0 (x-a) (b-a) (y-a))
    (hs : ∀ a x b y, K a x b y = K b y a x)
    (hw : ∀ e, Summable (tested K φ e)) :
    Summable (fun v => φ v * siteResponse K v) := by
  simpa only [siteResponse, tsum_mul_left] using
    (tested_bonds_summable K φ ht hs hw).prod

/-- The exact orientation change. The test may be signed and unbounded
provided the displayed endpoint sums are summable. -/
theorem reindex (K : Kernel) (φ : Site → ℝ)
    (ht : ∀ a x b y, K a x b y = K 0 (x-a) (b-a) (y-a))
    (hs : ∀ a x b y, K a x b y = K b y a x)
    (hw : ∀ e, Summable (tested K φ e)) :
    (∑' v, φ v * siteResponse K v) = directions (testMass K φ) := by
  have h := (tested_bonds_summable K φ ht hs hw).tsum_prod
  simp only [tsum_mul_left] at h
  unfold siteResponse directions
  rw [← h]
  simp only [mul_sum, two_assignments K φ ht hs]
  let F := fun i : Fin 4 => fun p : Site × Site =>
    tested K φ (step i) (endpointEquiv 0 p) +
    tested K φ (-step i) (endpointEquiv (step i) p)
  have hpos (i : Fin 4) := (endpointEquiv 0).summable_iff.mpr (hw (step i))
  have hneg (i : Fin 4) := (endpointEquiv (step i)).summable_iff.mpr (hw (-step i))
  have hF (i : Fin 4) (_ : i ∈ univ) : Summable (F i) := (hpos i).add (hneg i)
  refine (Summable.tsum_finsetSum hF).trans ?_
  refine sum_congr rfl fun i _ => ?_
  exact ((hpos i).tsum_add (hneg i)).trans
    (congrArg₂ (· + ·) ((endpointEquiv 0).tsum_eq (tested K φ (step i)))
      ((endpointEquiv (step i)).tsum_eq (tested K φ (-step i))))


/-- Product upper bound for a disconnection kernel. -/
def majorant (H : Site → ℝ) : Kernel := fun a x b y => H (x-a) * H (y-b)

theorem majorant_translate (H : Site → ℝ) (a x b y : Site) :
    majorant H a x b y = majorant H 0 (x-a) (b-a) (y-a) := by
  simp [majorant]

theorem majorant_exchange (H : Site → ℝ) (a x b y : Site) :
    majorant H a x b y = majorant H b y a x := mul_comm _ _

theorem majorant_nonneg {H : Site → ℝ} (hn : ∀ v, 0 ≤ H v) (a x b y : Site) :
    0 ≤ majorant H a x b y := mul_nonneg (hn _) (hn _)

theorem majorant_product {H : Site → ℝ} (hn : ∀ v, 0 ≤ H v)
    (hH : Summable H) (e : Site) :
    Summable (fun p : Site × Site => H p.1 * H (p.2-e)) := by
  have he : Summable (fun y => H (y-e)) := (Equiv.subRight e).summable_iff.mpr hH
  exact hH.mul_of_nonneg he hn (fun _ => hn _)

theorem majorant_bounded {H φ : Site → ℝ} {C : ℝ} (hn : ∀ v, 0 ≤ H v)
    (hH : Summable H) (hb : ∀ v, |φ v| ≤ C) (e : Site) :
    Summable (tested (majorant H) φ e) := by
  apply Summable.of_norm_bounded _ ((majorant_product hn hH e).mul_left C)
  intro p
  simp only [tested, majorant, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn _)]
  exact mul_le_mul_of_nonneg_right (hb _) (mul_nonneg (hn _) (hn _))

theorem majorant_one {H : Site → ℝ} (hn : ∀ v, 0 ≤ H v)
    (hH : Summable H) (e : Site) :
    Summable (tested (majorant H) (fun _ => 1) e) :=
  majorant_bounded hn hH (fun _ => le_rfl) e

theorem majorant_mass {H : Site → ℝ} (hn : ∀ v, 0 ≤ H v)
    (hH : Summable H) (e : Site) :
    testMass (majorant H) (fun _ => 1) e = (∑' x, H x)^2 := by
  have he : Summable (fun y => H (y-e)) := (Equiv.subRight e).summable_iff.mpr hH
  have ht : (∑' y, H (y-e)) = ∑' y, H y := (Equiv.subRight e).tsum_eq H
  simp only [testMass, tested, majorant, sub_zero, one_mul, pow_two]
  rw [← hH.tsum_mul_tsum he (majorant_product hn hH e), ht]

theorem directions_const (c : ℝ) : directions (fun _ => c) = 8 * c := by
  simp [directions]
  ring

theorem majorant_total {H : Site → ℝ} (hn : ∀ v, 0 ≤ H v) (hH : Summable H) :
    directions (testMass (majorant H) (fun _ => 1)) = 8 * (∑' x, H x)^2 := by
  rw [funext (majorant_mass hn hH)]
  exact directions_const _

theorem tested_summable {K : Kernel} {H φ : Site → ℝ}
    (hn : ∀ a x b y, 0 ≤ K a x b y)
    (hu : ∀ a x b y, K a x b y ≤ majorant H a x b y)
    (hw : ∀ e, Summable (tested (majorant H) φ e)) (e : Site) :
    Summable (tested K φ e) := by
  apply Summable.of_norm_bounded _ (hw e).abs
  intro p
  have h0 := hn 0 p.1 e p.2
  have h1 := hu 0 p.1 e p.2
  simp only [tested, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem site_nonneg {K : Kernel} (hn : ∀ a x b y, 0 ≤ K a x b y) (v : Site) :
    0 ≤ siteResponse K v :=
  tsum_nonneg fun _ => sum_nonneg fun _ _ => add_nonneg (hn _ _ _ _) (hn _ _ _ _)

/-- Pointwise uniform derivative bound, available even when K is not
monotone in the temperature parameter. -/
theorem site_le_majorant {K : Kernel} {H : Site → ℝ}
    (hn : ∀ a x b y, 0 ≤ K a x b y)
    (hu : ∀ a x b y, K a x b y ≤ majorant H a x b y)
    (hnH : ∀ v, 0 ≤ H v) (hH : Summable H) (v : Site) :
    siteResponse K v ≤ siteResponse (majorant H) v := by
  let F := fun (L : Kernel) (a : Site) => ∑ i : Fin 4,
    (L a 0 (a+step i) v + L a v (a+step i) 0)
  have hF : Summable (F (majorant H)) := by
    simpa only [F, one_mul] using
      (tested_bonds_summable (majorant H) (fun _ => 1)
        (majorant_translate H) (majorant_exchange H) (majorant_one hnH hH)).prod_factor v
  have hpos (a : Site) : 0 ≤ F K a :=
    sum_nonneg fun _ _ => add_nonneg (hn _ _ _ _) (hn _ _ _ _)
  have hle (a : Site) : F K a ≤ F (majorant H) a :=
    sum_le_sum fun _ _ => add_le_add (hu _ _ _ _) (hu _ _ _ _)
  exact (Summable.of_nonneg_of_le hpos hle hF).tsum_le_tsum hle hF

theorem majorant_site_summable {H : Site → ℝ} (hnH : ∀ v, 0 ≤ H v)
    (hH : Summable H) : Summable (siteResponse (majorant H)) := by
  simpa only [one_mul] using tested_site_summable (majorant H) (fun _ => 1)
    (majorant_translate H) (majorant_exchange H) (majorant_one hnH hH)

theorem tested_majorant_site_summable {H φ : Site → ℝ} (hnH : ∀ v, 0 ≤ H v)
    (hw : ∀ e, Summable (tested (majorant H) φ e)) :
    Summable (fun x => |φ x| * siteResponse (majorant H) x) := by
  simpa only [abs_mul, abs_of_nonneg (site_nonneg (majorant_nonneg hnH) _)] using
    (tested_site_summable _ φ (majorant_translate H) (majorant_exchange H) hw).abs

theorem directions_mono {F L : Site → ℝ} (h : ∀ x, F x ≤ L x) :
    directions F ≤ directions L :=
  sum_le_sum fun _ _ => add_le_add (h _) (h _)

end
end IsingLattice.Endpoint

namespace IsingLattice
noncomputable section

/-- The endpoint displacement test under the subprobability law. Division
has its intended probabilistic meaning for nonnegative β and summable G. -/
def endpointAvg (β : ℝ) (φ : Site → ℝ) : ℝ :=
  Endpoint.directions (Endpoint.testMass (J β) φ) / (8 * (chi β)^2)

/-- Disconnection probability averaged over the eight signed directions. -/
def q (β : ℝ) : ℝ := endpointAvg β (fun _ => 1)

/-- Full-lattice spin bubble, used only where the series converges. -/
def infiniteBubble (β : ℝ) : ℝ := ∑' v, (G β v)^2

end
end IsingLattice
