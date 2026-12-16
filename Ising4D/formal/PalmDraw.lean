import Ising4D.formal.PalmComparison
import Ising4D.formal.PalmExterior

/-!
# Free-volume convergence for a starred arm

The terminal is summed with the infinite-volume normaliser at each
finite volume. Signed test functions may depend on the volume. This
lets the outer test retain all its dependence on the inner observation.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

variable {β δ : ℝ} {l N : ℕ} {D S : Finset Site}

variable {H : Finset Edge}

def windowDraw (β : ℝ) (H : Finset Edge) (f : Counts H → ℝ) (S : Finset Site) : ℝ :=
  ∑ x ∈ S, (chi β)⁻¹ * finiteTest β H (pair 0 x) f S

theorem finiteTest_spin (β : ℝ) (H : Finset Edge) (S : Finset Site) (o x : S)
    (f : Counts H → ℝ) :
    finiteTest β H (pair o.val x.val) f S =
      observe (spinGraph S) (fun _ => β) (pair o x) (fun n => f (readCounts H S n)) := by
  have he : pad (spinInclusion S).edges (fun _ => β) = fun _ => β := by
    funext e
    exact pad_image (spinInclusion S).edges (fun _ => β) e
  have hz := (spinInclusion S).Z_pad (fun _ => β) 0
  rw [he,pad_zero] at hz
  have hw (n : Counts (bonds S)) :
      mass (graph S) (fun _ => β) (pair o.val x.val) n =
        mass (spinGraph S) (fun _ => β) (pair o x) n := by
    have hp : pad (spinInclusion S).edges n = n := by
      funext e
      exact pad_image (spinInclusion S).edges n e
    have hm := (spinInclusion S).mass_pad (fun _ => β) (pair o x) n
    rw [he,pad_pair,hp] at hm
    exact hm
  simp only [finiteTest,observe,observedRaw,hz,hw]

theorem windowDraw_eq (β : ℝ) (H : Finset Edge) (S : Finset Site) (o : S) (ho : o.val = 0)
    (f : Counts H → ℝ) :
    windowDraw β H f S =
      terminalObserve (spinGraph S) (fun _ => β) ∅ o (fun _ => (chi β)⁻¹)
        (fun _ n => f (readCounts H S n)) := by
  rw [windowDraw,← sum_attach,terminalObserve_eq_sum]
  apply sum_congr rfl
  intro x _
  rw [← ho,finiteTest_spin]
  simp [terminalWeight]

theorem windowDraw_term_abs (hβ : 0 ≤ β) (hs : Summable (G β))
    (H : Finset Edge) (f : Counts H → ℝ) (hf : ∀ q, |f q| ≤ 1)
    (S : Finset Site) (x : Site) :
    |(chi β)⁻¹ * finiteTest β H (pair 0 x) f S| ≤ (chi β)⁻¹ * G β x := by
  have hp := inv_nonneg.mpr (chi_pos hβ hs).le
  rw [abs_mul,abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ hp
  have he := observe_abs_le (graph S) (fun _ => β) (pair 0 x)
    (fun _ => hβ) (fun n => hf (readCounts H S n))
  rw [mul_one] at he
  exact he.trans (finiteCorr_le S hβ _)

theorem windowDraw_bound (hβ : 0 ≤ β) (hs : Summable (G β))
    (H : Finset Edge) (f : Counts H → ℝ) (hf : ∀ q, |f q| ≤ 1) (S : Finset Site) :
    |windowDraw β H f S| ≤ 1 := by
  unfold windowDraw
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ =>
    windowDraw_term_abs hβ hs H f hf S x).trans ?_)
  have ht := (hs.mul_left (chi β)⁻¹).sum_le_tsum S (fun x _ =>
    mul_nonneg (inv_nonneg.mpr (chi_pos hβ hs).le) (G_nonneg hβ x))
  rw [tsum_mul_left,show (∑' x, G β x) = chi β from rfl,
    inv_mul_cancel₀ (chi_pos hβ hs).ne'] at ht
  exact ht

theorem windowDraw_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (H : Finset Edge)
    (f : Finset Site → Counts H → ℝ) (g : Counts H → ℝ)
    (hf : ∀ S q, |f S q| ≤ 1)
    (ht : ∀ q, Tendsto (fun S => f S q) atTop (𝓝 (g q))) :
    Tendsto (fun S => windowDraw β H (f S) S) atTop
      (𝓝 ((armWeights hβ hs 0 H).avg (fun p => g p.2))) := by
  have hg (q : Counts H) : |g q| ≤ 1 :=
    le_of_tendsto (ht q).abs (Eventually.of_forall fun S => hf S q)
  have hi : Summable (fun p : Arm H => armMass β 0 H p * g p.2) :=
    (armWeights hβ hs 0 H).integrable fun p => hg p.2
  change Tendsto _ _ (𝓝 (∑' p : Arm H, armMass β 0 H p * g p.2))
  rw [hi.tsum_prod]
  simp only [armMass,one_div,mul_assoc,tsum_mul_left]
  let u (S : Finset Site) (x : Site) :=
    if x ∈ S then (chi β)⁻¹ * finiteTest β H (pair 0 x) (f S) S else 0
  have hu (x : Site) : Tendsto (fun S => u S x) atTop
      (𝓝 ((chi β)⁻¹ * test β H (pair 0 x) g)) := by
    refine ((varying_test_tendsto hβ H (pair 0 x) f g hf ht).const_mul _).congr' ?_
    filter_upwards [eventually_site x] with S hx
    simp only [u,if_pos hx]
  have hbound (S : Finset Site) (x : Site) : ‖u S x‖ ≤ (chi β)⁻¹ * G β x := by
    rw [Real.norm_eq_abs]
    unfold u
    split
    · exact windowDraw_term_abs hβ hs H (f S) (hf S) S x
    · rw [abs_zero]
      exact mul_nonneg (inv_nonneg.mpr (chi_pos hβ hs).le) (G_nonneg hβ x)
  have ht' := tendsto_tsum_of_dominated_convergence (f := u)
    (hs.mul_left (chi β)⁻¹) hu (Eventually.of_forall hbound)
  simp only [test,tsum_mul_left] at ht'
  refine ht'.congr fun S => ?_
  rw [tsum_eq_sum (s := S) (fun x hx => if_neg hx)]
  exact sum_congr rfl fun x hx => if_pos hx


end
end IsingLattice.Cylinder
