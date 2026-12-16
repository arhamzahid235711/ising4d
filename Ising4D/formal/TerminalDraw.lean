import Ising4D.formal.WeightedCurrent
import Ising4D.formal.StarLaw

/-!
# Forgetting the marked endpoint of an unreduced arm

For a source law with a full row of mass one, forgetting the endpoint
gives an actual probability on the lattice count space. With the
constant rule this is the same starCurrent as in the survival proof.
-/

namespace IsingLattice.Cylinder.Modified

noncomputable section

open MeasureTheory IsingCurrent CurrentSwitch
open scoped Classical ENNReal

variable {γ Z : ℝ} {o : Site} {h : Site → ℝ}

def draw (γ : ℝ) (o : Site) (h : Site → ℝ) : Measure (Counts Edge) :=
  (terminal (fun _ => γ) ∅ o h).map Prod.snd

theorem full_spin (γ : ℝ) (A : Bits Site) :
    freeSpin (fun _ => γ) A = freeCorr γ A := rfl

theorem full_mass (t : RowData γ o h) :
    terminal (fun _ => γ) ∅ o h Set.univ = ENNReal.ofReal (∑' y, G γ (y-o) * h y) := by
  rw [terminal_total t ⟨fun _ => t.beta, fun _ => le_rfl⟩]
  exact congrArg ENNReal.ofReal (tsum_congr fun y => by
    simp only [terminalWeight,Set.not_mem_empty,or_self,if_false,full_spin γ,
      freeCorr_pair t.beta,mul_comm])

theorem full_probability (t : RowData γ o h)
    (hs : HasSum (fun y => G γ (y-o) * h y) 1) :
    IsProbabilityMeasure (terminal (fun _ => γ) ∅ o h) :=
  ⟨by rw [full_mass t,hs.tsum_eq,ENNReal.ofReal_one]⟩

theorem draw_probability (t : RowData γ o h)
    (hs : HasSum (fun y => G γ (y-o) * h y) 1) : IsProbabilityMeasure (draw γ o h) := by
  letI := full_probability t hs
  exact ⟨by rw [draw,Measure.map_apply measurable_snd MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem star_draw (hγ : 0 ≤ γ) (hs : Summable (G γ)) (o : Site) :
    draw γ o (fun _ => (chi γ)⁻¹) = starCurrent γ o := by
  ext U hU
  rw [draw,Measure.map_apply measurable_snd hU,terminal,Measure.sum_apply_of_countable,
    starCurrent,Measure.smul_apply,smul_eq_mul,terminalSum,Measure.sum_apply_of_countable,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [Measure.smul_apply,smul_eq_mul,current_const hγ,Measure.map_apply
    measurable_prodMk_left (hU.preimage measurable_snd)]
  simp only [terminalWeight,Set.not_mem_empty,or_self,if_false,
    ENNReal.ofReal_inv_of_pos (chi_pos hγ hs)]
  rfl

theorem fixed_draw (hγ : 0 ≤ γ) (o y : Site) (hp : 0 < G γ (y-o)) :
    draw γ o (fixedWeight γ o y) = probability γ (pair o y) := by
  ext U hU
  rw [draw,Measure.map_apply measurable_snd hU,terminal,Measure.sum_apply_of_countable,
    probability,Measure.smul_apply,freeCorr_pair hγ,tsum_eq_single y]
  · rw [Measure.smul_apply,current_const hγ,Measure.map_apply measurable_prodMk_left
      (hU.preimage measurable_snd)]
    simp only [terminalWeight,Set.not_mem_empty,or_self,if_false,fixedWeight,if_true,
      ENNReal.ofReal_inv_of_pos hp]
    rfl
  · intro x hx
    simp [terminalWeight,fixedWeight,hx]

theorem draw_integral (γ : ℝ) (o : Site) (h : Site → ℝ) (f : Counts Edge → ℝ)
    (hf : Measurable f) :
    ∫ n, f n ∂draw γ o h = ∫ p, f p.2 ∂terminal (fun _ => γ) ∅ o h :=
  integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable

end
end IsingLattice.Cylinder.Modified
