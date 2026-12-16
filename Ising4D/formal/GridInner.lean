import Ising4D.formal.GridJoint
import Ising4D.formal.GridDraw

/-!
# The inner marginal under the original terminal weights

Keep the same endpoint rule with full mass one at o and allow the
inner source a to move. The comparison is absolute at a. In the
centred case both sides are probability laws without rescaling.
-/

namespace IsingLattice.Grid

noncomputable section

open MeasureTheory IsingCurrent Cylinder Cylinder.Modified
open scoped Classical

variable {γ Z d : ℝ} {o a : Site} {m n M : ℕ} {h : Site → ℝ}

theorem Comparison.inner_raw (q : Comparison γ o h m n M d) (hγ : 0 ≤ γ)
    (hs : Summable (G γ)) (u : RowData γ a h) (t : RowData γ o h)
    (ht : HasSum (fun y => G γ (y-o) * h y) 1) (ha : maxRadius (a-o) ≤ m)
    (f : Counts Edge → ℝ) (hf : Measurable f) (hw : Observes (innerSide o m) f)
    (hb : ∀ w, |f w| ≤ Z) :
    |(∫ w, f w ∂draw γ a h) - ∫ w, f w ∂starCurrent γ a| ≤ Z*d := by
  letI := full_probability t ht
  letI := terminal_finite (RowData.constant hγ hs a) (κ := fun _ => γ)
    ⟨fun _ => hγ,fun _ => le_rfl⟩ ∅
  have hq := q.sections hs u t (Changes.full hγ o m M) ha (by simp)
    (fun p => f p.2) (hf.comp measurable_snd) (fun _ => hb _)
  have he (r l) : f (splice (innerSide o m) (outerSide o M) r l) = f r :=
    hw _ _ fun _ hi => if_pos hi
  simp only [singleView,productView,he,Set.empty_union] at hq
  rw [integral_fun_fst (f := fun p : EndpointSpace => f p.2),
    measureReal_univ_eq_one,one_smul] at hq
  rw [← star_draw hγ hs a,draw_integral _ _ _ _ hf,draw_integral _ _ _ _ hf]
  exact hq

theorem Comparison.inner (q : Comparison γ o h m n M d) (hγ : 0 ≤ γ)
    (hs : Summable (G γ)) (t : RowData γ o h)
    (ht : HasSum (fun y => G γ (y-o) * h y) 1)
    (f : Counts Edge → ℝ) (hf : Measurable f) (hw : Observes (innerSide o m) f)
    (hb : ∀ w, |f w| ≤ Z) :
    |(∫ w, f w ∂draw γ o h) - ∫ w, f w ∂starCurrent γ o| ≤ Z*d :=
  q.inner_raw hγ hs t t ht (by simp) f hf hw hb

end
end IsingLattice.Grid
