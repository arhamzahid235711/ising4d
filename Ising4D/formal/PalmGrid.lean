import Ising4D.formal.PalmWidth

/-!
# Deriving the fine mesh hypotheses from spin and geometric inputs

The same estimate controls a single shell and the entire remaining
exterior. It is applied before any marked expectation is rescaled.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

variable {M s : ℝ} {i z : ℕ}

private theorem radii_joint (hβ : 0 ≤ β) (hG : Summable (G β))
    (h : Growth β K) (hm : PowerMix β ε K M U) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ha : Ample A K M ε (mass β U))
    (ht : ((n:ℝ)+2)*d = mass β U) (hd : (mass β U)^ε ≤ d) (hda : d ≤ mass β U)
    (hi : i ≤ n) (hz : radii β d U n (i+1) ≤ z) (hz' : z ≤ U) :
    CountTV β (radii β d U n i) (radii β d U n (i+1)) z ((d/mass β U)^4) := by
  obtain ⟨hL,hr,hj,_⟩ := radii_step hβ hG h (ha.2.2.1.trans hd) ht hi
  have hp := zero_lt_one.trans_le ha.1
  have hl := (mass_mono β (radii_le β d U n i)).trans (show mass β U ≤ 2*mass β U by linarith)
  have hx := hm.step h hp hd hda hε hε' hL hr.le hl hj ha.2.2.2.1 hz hz'
  refine hx.weaken ?_
  rw [← one_div_pow]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right ((one_le_rpow ha.1 hε.le).trans hd) hp.le) _

theorem radii_mesh (hβ : 0 ≤ β) (hG : Summable (G β)) (hA : InfraredMajorant β A)
    (h : Growth β K) (hm : PowerMix β ε K M U) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ha : Ample A K M ε (mass β U))
    (ht : ((n:ℝ)+2)*d = mass β U) (hd : (mass β U)^ε ≤ d) (hda : d ≤ mass β U) :
    Mesh β (mass β U) d (radii β d U n) n ∧
    ∀ i < n, CountTV β (radii β d U n i) (radii β d U n (i+1)) U (d/mass β U) := by
  let R := radii β d U n
  have hp := zero_lt_one.trans_le ha.1
  have hd' := (one_le_rpow ha.1 hε.le).trans hd
  have hk := ha.2.2.1.trans hd
  have hR : Monotone R := radii_mono β U n (zero_le_one.trans hd')
  constructor
  · intro i hi
    obtain ⟨hL,hr,hj,h₁⟩ := radii_step hβ hG h hk ht hi.le
    obtain ⟨_,hz,_,h₂⟩ := radii_step hβ hG h hk ht (show i+1 ≤ n by omega)
    change 2*radii β d U n (i+1) < radii β d U n (i+2) at hz
    have hl := (mass_mono β (radii_le β d U n i)).trans (show mass β U ≤ 2*mass β U by linarith)
    have hg := (power_gap h hp hd hda hε.le hε' hL hr.le hl hj).1
    have hu := hR (show i+1 ≤ i+2 by omega)
    have hu' := hR (show i ≤ i+1 by omega)
    refine ⟨radii_joint hβ hG h hm hε hε' ha ht hd hda hi.le hu (radii_le _ _ _ _ _),
      ha.strip (by linarith only [h.1]) hε hβ hG hA hL hr.le (by omega) hd' hg, ?_, ?_, ?_⟩
    · rw [mass_band β (by omega)]
      exact (h.2.1 (by omega)).trans (by linarith only [hk,h.1])
    · rw [mass_band β hu']
      exact h₁
    · rw [mass_band β hu]
      exact h₂
  · intro i hi
    refine (radii_joint hβ hG h hm hε hε' ha ht hd hda hi.le (radii_le _ _ _ _ _)
      le_rfl).weaken ?_
    have hm' := pow_le_pow_of_le_one (div_nonneg (zero_le_one.trans hd') hp.le)
      ((div_le_one hp).mpr hda) (show 1 ≤ (4:ℕ) by norm_num)
    simpa only [pow_one] using hm'

/-- A witness for the mesh and exterior estimates used in the finite and
infinite observation theorems. The radius sequence is the first-passage
choice with the prescribed final cutoff. -/
theorem exists_mesh (hβ : 0 ≤ β) (hG : Summable (G β)) (hA : InfraredMajorant β A)
    (h : Growth β K) (hm : PowerMix β ε K M U) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ha : Ample A K M ε (mass β U)) :
    ∃ (n : ℕ) (d : ℝ) (R : ℕ → ℕ), 0 < d ∧ d ≤ mass β U ∧ (n:ℝ)*d ≤ mass β U ∧
      Monotone R ∧ R (n+1) = U ∧ mass β (R 1) ≤ 3*d ∧ Mesh β (mass β U) d R n ∧
      (∀ i < n, CountTV β (R i) (R (i+1)) (R (n+1)) (d/mass β U)) ∧
      d/mass β U ≤ 2*(mass β U)^(-1+ε) := by
  obtain ⟨n,_,d,ht,hd,hda,hw⟩ := ha.width
  have hp := (rpow_pos_of_pos (zero_lt_one.trans_le ha.1) ε).trans_le hd
  obtain ⟨hf,hf'⟩ := radii_mesh hβ hG hA h hm hε hε' ha ht hd hda
  refine ⟨n,d,radii β d U n,hp,hda,by linarith only [ht,hp],radii_mono _ _ _ hp.le,
    radii_end _ _ _ _,radii_start hβ hG h (ha.2.2.1.trans hd) ht,hf,?_,hw⟩
  rw [radii_end]
  exact hf'

theorem power_transform (hβ : 0 ≤ β) (hG : Summable (G β)) (hA : InfraredMajorant β A)
    (h : Growth β K) (hm : PowerMix β ε K M U) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ha : Ample A K M ε (mass β U)) (hs : 0 ≤ s) :
    |transform β (box U) (s/mass β U) - 1/(1+s/2)^2| ≤
      21070*(mass β U)^(-1+ε)*(1+s)^2 := by
  obtain ⟨n,d,R,hd,hda,hn,hR,ht,hi,hf,_,hw⟩ := exists_mesh hβ hG hA h hm hε hε' ha
  have hx := mesh_endpoint hβ hG (zero_lt_one.trans_le ha.1) hd hda hs hn hR
    (show weightSum β (box (R (n+1))) = mass β U by rw [ht]; rfl) hi hf
  rw [ht] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith only [hw]) (sq_nonneg _))

theorem power_annulus (hβ : 0 ≤ β) (hG : Summable (G β)) (hA : InfraredMajorant β A)
    (h : Growth β K) (hm : PowerMix β ε K M U) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ha : Ample A K M ε (mass β U)) (hs : 0 ≤ s) (hr : r ≤ U) :
    |transform β (radialBand r U) (s/mass β U) - annulusCurve (clock β (mass β U) r) s| ≤
      42200*(mass β U)^(-1+ε)*(1+s)^4 := by
  obtain ⟨n,d,R,hd,hda,hn,hR,ht,hi,hf,hf',hw⟩ := exists_mesh hβ hG hA h hm hε hε' ha
  have hx := mesh_annulus hβ hG (zero_lt_one.trans_le ha.1) hd hda hs hn hR
    (show weightSum β (box (R (n+1))) = mass β U by rw [ht]; rfl) hi hf hf' (hr.trans ht.ge)
  rw [ht] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith only [hw]) (by positivity))

end
end IsingLattice.PalmEstimate
