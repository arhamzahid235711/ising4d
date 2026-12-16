import Ising4D.formal.SpinContinuity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Sitewise derivative at a summable temperature with room above it

For each occupied bond both endpoint assignments contribute. The finite
derivatives converge with volume and temperature changing jointly. Domination
uses a single summable row at the larger inverse temperature. We apply the
local uniform derivative theorem only after proving this joint limit.
-/

namespace IsingLattice
noncomputable section
open IsingCurrent CurrentSwitch Finset Filter
open scoped Topology

def localTerm (S : Finset Site) (t : ℝ) (y a : Site) (i : Fin 4) : ℝ :=
  if a ∈ S ∧ a + step i ∈ S then
    finiteJ S t a 0 (a+step i) y + finiteJ S t a y (a+step i) 0
  else 0

def localResponse (S : Finset Site) (y : Site) (t : ℝ) : ℝ :=
  ∑' a : Site, ∑ i : Fin 4, localTerm S t y a i

theorem localResponse_eq (S : Finset Site) (y : Site) (t : ℝ) :
    localResponse S y t = ∑ e : bonds S,
      (finiteJ S t e.val.1 0 e.val.2 y + finiteJ S t e.val.1 y e.val.2 0) := by
  unfold localResponse
  rw [tsum_eq_sum (s := S), sum_bonds S (fun a b => finiteJ S t a 0 b y + finiteJ S t a y b 0)]
  · exact sum_congr rfl fun a ha => sum_congr rfl fun i _ => by simp [localTerm,ha]
  · intro a ha
    simp [localTerm,ha]

theorem spinPair_hasDerivAt (S : Finset Site) {t : ℝ} (ht : 0 ≤ t) (y : Site)
    (h0 : (0 : Site) ∈ S) (hy : y ∈ S) :
    HasDerivAt (fun b => spinPair S b 0 y) (localResponse S y t) t := by
  let X : S := ⟨0,h0⟩
  let Y : S := ⟨y,hy⟩
  have h := twoPoint_hasDerivAt (spinGraph S) (fun _ => 1) X Y t ht (fun _ => zero_le_one)
  simp only [mul_one,one_mul] at h
  have he : (fun b => spinPair S b 0 y) =
      (fun b => correlation (spinGraph S) (fun _ => b) (pair X Y)) := by
    funext b
    rw [spinPair_eq b h0 hy, finiteCorr_embed_pair S b X Y]
  rw [he, localResponse_eq]
  apply h.congr_deriv
  refine sum_congr rfl fun e _ => ?_
  exact congrArg₂ (· + ·)
    (finiteJ_eq S ht ((spinGraph S).left e) X ((spinGraph S).right e) Y).symm
    (finiteJ_eq S ht ((spinGraph S).left e) Y ((spinGraph S).right e) X).symm

theorem localTerm_norm_le (S : Finset Site) {t γ : ℝ} (ht : 0 ≤ t) (htg : t ≤ γ)
    (y : Site) (h0 : (0 : Site) ∈ S) (hy : y ∈ S) (a : Site) (i : Fin 4) :
    ‖localTerm S t y a i‖ ≤ G γ (0-a) + G γ (y-a) := by
  have hγ := ht.trans htg
  unfold localTerm
  split
  · rename_i he
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (finiteJ_nonneg S ht he.1 h0 he.2 hy)
      (finiteJ_nonneg S ht he.1 hy he.2 h0))]
    exact add_le_add
      ((finiteJ_le S ht htg he.1 h0 he.2 hy).trans
        (mul_le_of_le_one_right (G_nonneg hγ _) (G_le_one hγ _)))
      ((finiteJ_le S ht htg he.1 hy he.2 h0).trans
        (mul_le_of_le_one_right (G_nonneg hγ _) (G_le_one hγ _)))
  · rw [norm_zero]
    exact add_nonneg (G_nonneg hγ _) (G_nonneg hγ _)

theorem localTerm_joint {β γ : ℝ} (hβ : 0 < β) (hbg : β < γ)
    (hs : Summable (G γ)) (y a : Site) (i : Fin 4) :
    Tendsto (fun p : Finset Site × ℝ => localTerm p.1 p.2 y a i)
      (atTop ×ˢ 𝓝 β) (𝓝 (J β a 0 (a+step i) y + J β a y (a+step i) 0)) := by
  apply ((finiteJ_joint hβ hbg hs a 0 (a+step i) y).add
    (finiteJ_joint hβ hbg hs a y (a+step i) 0)).congr'
  filter_upwards [tendsto_fst.eventually (eventually_site a),
    tendsto_fst.eventually (eventually_site (a+step i))] with p ha hb
  exact (if_pos (And.intro ha hb)).symm

theorem localResponse_joint {β γ : ℝ} (hβ : 0 < β) (hbg : β < γ)
    (hs : Summable (G γ)) (y : Site) :
    Tendsto (fun p : Finset Site × ℝ => localResponse p.1 y p.2)
      (atTop ×ˢ 𝓝 β) (𝓝 (∑' a : Site, ∑ i : Fin 4,
        (J β a 0 (a+step i) y + J β a y (a+step i) 0))) := by
  have he (x : Site) : Summable (fun a => G γ (x-a)) :=
    hs.comp_injective sub_right_injective
  have hu : Summable (fun a : Site => (4:ℝ) * (G γ (0-a) + G γ (y-a))) :=
    ((he 0).add (he y)).mul_left _
  refine tendsto_tsum_of_dominated_convergence
    (f := fun p : Finset Site × ℝ => fun a => ∑ i : Fin 4, localTerm p.1 p.2 y a i)
    hu (fun a => tendsto_finset_sum _ (fun i _ => localTerm_joint hβ hbg hs y a i)) ?_
  filter_upwards [tendsto_fst.eventually (eventually_site 0),
    tendsto_fst.eventually (eventually_site y),
    tendsto_snd.eventually (Icc_mem_nhds hβ hbg)] with p h0 hy ht
  intro a
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => localTerm_norm_le p.1 ht.1 ht.2 y h0 hy a i)).trans
  simp [mul_add]

/-- For each fixed terminal, take the derivative of the actual free limit.
Only nonnegativity and summability at a larger parameter are assumed. -/
theorem G_hasDerivAt {β γ : ℝ} (hβ : 0 < β) (hbg : β < γ)
    (hs : Summable (G γ)) (y : Site) :
    HasDerivAt (fun t => G t y) (∑' a : Site, ∑ i : Fin 4,
      (J β a 0 (a+step i) y + J β a y (a+step i) 0)) β := by
  refine hasDerivAt_of_tendstoUniformlyOnFilter
    (l := (atTop : Filter (Finset Site))) (f := fun S t => spinPair S t 0 y)
    (f' := fun S t => localResponse S y t)
    (g' := fun _ => ∑' a : Site, ∑ i : Fin 4, (J β a 0 (a+step i) y + J β a y (a+step i) 0))
    ?_ ?_ ?_
  · apply Metric.tendstoUniformlyOnFilter_iff.mpr
    intro ε hε
    simpa only [dist_comm] using (Metric.tendsto_nhds.mp
      (localResponse_joint hβ hbg hs y) ε hε)
  · filter_upwards [tendsto_fst.eventually (eventually_site 0),
      tendsto_fst.eventually (eventually_site y),
      tendsto_snd.eventually (Icc_mem_nhds hβ hbg)] with p h0 hy ht
    exact spinPair_hasDerivAt p.1 ht.1 y h0 hy
  · filter_upwards [Icc_mem_nhds hβ hbg] with t ht
    exact spinPair_tendsto ht.1 0 y

end
end IsingLattice
