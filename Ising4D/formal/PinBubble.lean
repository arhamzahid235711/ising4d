import Ising4D.formal.PinWindow
import Ising4D.formal.NarrowQ
import Ising4D.formal.WindowGrid
import Ising4D.formal.LatticeBubble

/-!
# Two remaining price inputs for the spectral bubble slope

The opposite roots are chosen transverse to the measured coordinate.
The early mass ratio and the three products are the uniform thermal
ones. The threshold for the terminal labels and the two powers of the
relative width are fixed in PinWindow.
-/

namespace IsingLattice.Narrow
noncomputable section
open Filter Real Thermal PalmEstimate Charges FreeEndpoint Endpoint Spectral
open scoped Topology

variable {D W : ℝ} {i j : Fin 4}

def poleRoot (j : Fin 4) (t : ℝ) : Site := Sliding.ray j (radius 350 t)

theorem poleRoot_size (j : Fin 4) (t : ℝ) : maxRadius (poleRoot j t) ≤ radius 350 t := by
  rw [maxRadius_le,mem_box]
  intro i
  unfold poleRoot Sliding.ray
  split <;> omega

theorem poleRoot_gap (j : Fin 4) (t : ℝ) :
    radius 350 t ≤ maxRadius (poleRoot j t - -poleRoot j t) := by
  have h := (mem_box.mp (maxRadius_le.mp
    (le_refl (maxRadius (poleRoot j t - -poleRoot j t))))) j
  simp only [Pi.sub_apply,Pi.neg_apply,poleRoot,Sliding.ray,if_true] at h
  unfold poleRoot
  omega

theorem clip_test (i : Fin 4) {t : ℝ} (h : CutoffRange t) :
    (∀ x, 0 ≤ clipSquare i (Endpoint.level i t) x) ∧ (∀ x, clipSquare i (Endpoint.level i t) x ≤ 1) := by
  have hR : 0 < Endpoint.level i t := mul_pos (height_pos i (sub_pos.mpr h.2.1) h.subcritical.2.2)
    (Real.rpow_pos_of_pos h.pos _)
  exact ⟨fun x => div_nonneg (le_min (sq_nonneg _) hR.le) hR.le,
    fun x => le_trans (le_abs_self _) (clipSquare_bound i hR _)⟩

/-- No symmetry of the deleted law is needed. Equality of the chosen
coordinate at the two pole roots is the relevant translation identity. -/
theorem pin_ratios (hij : i ≠ j) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hw : ∀ᶠ t in 𝓝[>] 0, w (betaC-t) (radius 395 t) (radius 385 t) ≤ W/B t)
    (hd : ∀ᶠ t in 𝓝[>] 0, poleRemainder t D (poleRoot j t) (-poleRoot j t)) :
    ∃ K, RatioCuts i K := by
  obtain ⟨Q,hQ,hq⟩ := narrow_cut (show (0:ℝ)<400 by norm_num)
  let K := max Q (pinConstant W D (shellCost 360) (shellCost 400))
  have hk : Q ≤ K := le_max_left _ _
  refine ⟨K,?_⟩
  filter_upwards [CutoffRange.eventually,endpoint_marked hW hD,hw,hd,hq,
    eventually_windows,width_top.eventually_ge_atTop 1] with t ht hm hu hh hv hx he
  obtain ⟨L,hL,hs,hn,hp⟩ := hx
  have h₁ := hQ.trans hk
  have hn' := (poleRoot_size j t).trans hn
  have hε : 1/T t ≤ K*relative t := by
    rw [relative,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le h₁ he) ht.pos.le
  have hl : Q*T t ^ (-(99:ℝ)/100) ≤ K*relative t := by
    rw [relative_eq ht.pos]
    exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg ht.pos.le _)
  refine ⟨K*relative t,L,poleRoot j t,-poleRoot j t,hL,hε,by rw [relative_eq ht.pos],
    hn',by rwa [maxRadius_neg],?_,hp,hv _ hs _ hl,?_⟩
  · simp [poleRoot,Sliding.ray,hij]
  · exact hm K (le_max_right _ _) hu _ _ (poleRoot_gap j t) hh _
      (clip_test i ht).1 (clip_test i ht).2

theorem pin_bubble (hij : i ≠ j) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hw : ∀ᶠ t in 𝓝[>] 0, w (betaC-t) (radius 395 t) (radius 385 t) ≤ W/B t)
    (hd : ∀ᶠ t in 𝓝[>] 0, poleRemainder t D (poleRoot j t) (-poleRoot j t)) :
    ∃ A, 0 < A ∧ Rate (fun t => spatialD i (betaC-t)) A (1/2) ∧
      0 < bubbleCoeff A ∧ Rate bubbleRatio (bubbleCoeff A) (1/80) := by
  obtain ⟨_,h⟩ := pin_ratios hij hW hD hw hd
  exact h.lattice_bubble

end
end IsingLattice.Narrow
