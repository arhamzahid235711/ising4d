import Ising4D.formal.GestAveraged
import Ising4D.formal.GestQCut
import Ising4D.formal.GestSplit

/-!
# Moving a local price to the free limit

At either observation radius the inner hole pattern ranges over a
finite family. Uniform approximation on this family leaves the
exterior detector in its own finite volume. That detector may vary
with volume and with both interior starting points.
-/

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent Charges Cylinder Depleted Filter Thermal Narrow Finset
open scoped Classical Topology

variable {S : Finset Site} {γ t C K ε : ℝ}

theorem avg_close {α : Type*} (W : PalmWeights α) {f g : α → ℝ} {M : ℝ}
    (hg : ∀ i, |g i| ≤ M) (he : ∀ i, |f i - g i| ≤ ε) :
    |W.avg f - W.avg g| ≤ ε := by
  apply W.avg_diff (M := ε+M) _ hg he
  intro i
  exact (abs_sub_abs_le_abs_sub _ _).trans (he i) |> fun h =>
    (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl (hg i))

theorem local_uniform (hγ : 0 ≤ γ) (hs : Summable (G γ)) (d r : ℕ) (he : 0 < ε) :
    ∀ᶠ S : Finset Site in atTop, ∀ P : Finset Site,
      |localCost γ S d r P - localPrice (U γ d) r P| ≤ ε := by
  have hf (P : Finset Site) : ∀ᶠ S : Finset Site in atTop,
      |localCost γ S d r P - localPrice (U γ d) r P| ≤ ε :=
    close_limit (finiteLocalCost_tendsto hγ hs (inner r P) d (star_bound hγ hs)
      (star_bound hγ hs)) he
  filter_upwards [(eventually_all_finset (box r).powerset).mpr (fun P _ => hf P)] with S h P
  have hP := h (box r ∩ P) (mem_powerset.mpr inter_subset_left)
  have heq : inner r (box r ∩ P) = inner r P := by
    ext z
    simp only [inner,Set.mem_inter_iff,mem_earlier,mem_inter,mem_coe]
    tauto
  rw [localPrice_inner,localCost,heq] at hP
  exact hP

theorem local_bound (hγ : 0 ≤ γ) (hs : Summable (G γ)) (d r : ℕ) (P : Finset Site) :
    |localPrice (U γ d) r P| ≤ 16*γ := by
  obtain ⟨hn,hu⟩ := U_bounds hγ hs d (inner r P)
  exact (abs_of_nonneg hn).trans_le hu

theorem local_mean (hγ : 0 ≤ γ) (hs : Summable (G γ)) (d r : ℕ) (he : 0 < ε) :
    ∀ᶠ S : Finset Site in atTop,
      |(palmWeights hγ hs 0).avg (localCost γ S d r) - w γ d r| ≤ ε := by
  filter_upwards [local_uniform hγ hs d r he] with S h
  exact avg_close _ (local_bound hγ hs d r) h

theorem abs_product {α X Y : Type*} (W : PalmWeights α) {p : α → X} {q : α → Y}
    (h : W.Split p q ε) {f : X → ℝ} {g : Y → ℝ}
    {M : ℝ} (hp : 0 < M) (hf : ∀ x, |f x| ≤ M) (hg : ∀ y, |g y| ≤ 1) :
    |W.avg (fun i => f (p i) * g (q i)) -
      W.avg (fun i => f (p i)) * W.avg (fun i => g (q i))| ≤ M*ε := by
  have hb (x y) : |M⁻¹ * (f x * g y)| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),abs_mul,inv_mul_le_iff₀ hp,mul_one]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (hf _)
  have he := h _ hb
  have hh (i) : W.avg (fun j => M⁻¹*(f (p i) * g (q j))) =
      M⁻¹ * (W.avg (fun j => g (q j)) * f (p i)) := by
    rw [W.avg_mul,W.avg_mul,mul_comm (f (p i))]
  simp_rw [hh] at he
  rw [W.avg_mul,W.avg_mul,W.avg_mul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp,mul_comm (W.avg (fun i => g (q i)))] at he
  exact he

def farTest (t γ : ℝ) (a b : S) (P : Finset Site) : ℝ :=
  exterior S γ (far (radius 330 t) P) a b (wall t)

theorem far_abs (hγ : 0 ≤ γ) (hs : Summable (G γ)) (t : ℝ) (a b : S) (P) :
    |farTest t γ a b P| ≤ 1 := by
  obtain ⟨hn,hu⟩ := exterior_bounds hγ hs (far (radius 330 t) P) a b (wall t)
  exact (abs_of_nonneg hn).trans_le hu

theorem far_outside (t γ : ℝ) (a b : S) (P) :
    farTest t γ a b (P \ box (radius 330 t)) = farTest t γ a b P := by
  have h : far (radius 330 t) (P \ box (radius 330 t)) = far (radius 330 t) P := by
    ext z
    simp only [far,retain,Set.mem_diff,mem_earlier,mem_sdiff,mem_coe]
    tauto
  rw [farTest,farTest,h]

theorem free_split (hγ : 0 ≤ γ) (hs : Summable (G γ)) (a b : S) (d r : ℕ)
    (hsplit : (palmWeights hγ hs 0).Split (fun P => box r ∩ P)
      (fun P => P \ box (radius 330 t)) ε) :
    let W := palmWeights hγ hs 0
    |W.avg (fun P => localPrice (U γ d) r P * farTest t γ a b P) -
      w γ d r * W.avg (farTest t γ a b)| ≤ (16*γ+1)*ε := by
  intro W
  have h := abs_product W hsplit (show 0 < 16*γ+1 by positivity)
    (f := localPrice (U γ d) r) (fun P => (local_bound hγ hs d r P).trans
      (le_add_of_nonneg_right zero_le_one)) (far_abs hγ hs t a b)
  simp_rw [localPrice_inner,far_outside] at h
  exact h

end
end IsingLattice.Gest
