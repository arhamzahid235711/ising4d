import Ising4D.formal.WeightedCurrent
import Ising4D.formal.TemperatureCylinder
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint limiting tests in two independently reduced graphs

The ordered product is taken after both endpoints have their original
full-lattice weights. The observation retains the second endpoint, the
first count restriction and the second count restriction jointly.
-/

namespace IsingLattice.Cylinder.Modified

noncomputable section

open MeasureTheory IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology

variable {κ ν : Edge → ℝ} {γ M : ℝ} {H : Finset Edge} {a b : Site} {h k : Site → ℝ}

theorem terminalSites_mem (S : Finset Site) (x : S) {y : Site}
    (hy : y ∈ terminalSites (graph S) x.val) : y ∈ S := by
  rcases mem_insert.mp hy with rfl|hy
  · exact x.property
  rcases mem_union.mp hy with h|h
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact (mem_bonds.mp e.property).1.1
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact (mem_bonds.mp e.property).1.2

/-- Transfer from the graph with isolated exterior vertices to the
finite vertex type. The endpoint mask is pulled back as well. -/
theorem terminal_restrict (S : Finset Site) (j : bonds S → ℝ)
    (X : Set Site) (x : S) (h : Site → ℝ) (f : Site → Counts (bonds S) → ℝ) :
    terminalObserve (graph S) j X x.val h f =
      terminalObserve (spinGraph S) j {z : S | z.val ∈ X} x
        (fun y => h y.val) (fun y => f y.val) := by
  have hs : Function.support (fun y =>
      terminalWeight h X x.val y * observe (graph S) j (pair x.val y) (f y)) ⊆
      Set.range (embedSites S) := by
    intro y hy
    by_cases hv : y ∈ terminalSites (graph S) x.val
    · exact ⟨⟨y,terminalSites_mem S x hv⟩,rfl⟩
    · exact (hy (by simp only [observe_of_not_terminalSites _ _ _ _ hv,mul_zero])).elim
  rw [← (terminalObserve_hasSum _ _ _ _ _ _).tsum_eq,← (embedSites S).injective.tsum_eq hs,
    tsum_fintype,terminalObserve_eq_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← Temperature.observe_spin, pad_pair]
  rfl

theorem terminal_joint_limit (t : RowData γ a h) (r : Reduced γ κ)
    (u : RowData γ b k) (v : Reduced γ ν) (X Y : Set Site)
    (f : Site → Counts H → Counts H → ℝ) (hb : ∀ y n l, |f y n l| ≤ M) :
    Tendsto (fun S => terminalObserve (graph S) (profile κ S) X a h
      (fun _ n => terminalObserve (graph S) (profile ν S) Y b k
        (fun y l => f y (readCounts H S n) (readCounts H S l)))) atTop
      (𝓝 (∫ p, f p.2.1 (H.restrict (π := fun _ => ℕ) p.1.2)
        (H.restrict (π := fun _ => ℕ) p.2.2)
          ∂(terminal κ X a h).prod (terminal ν Y b k))) := by
  letI := terminal_finite t r X
  letI := terminal_finite u v Y
  let g (p : EndpointSpace × EndpointSpace) :=
    f p.2.1 (H.restrict (π := fun _ => ℕ) p.1.2) (H.restrict (π := fun _ => ℕ) p.2.2)
  have hm : Measurable g := by
    have he := Finset.measurable_restrict (X := fun _ => ℕ) H
    exact (measurable_of_countable (fun p : Site × Counts H × Counts H =>
      f p.1 p.2.1 p.2.2)).comp ((measurable_fst.comp measurable_snd).prodMk
        ((he.comp (measurable_snd.comp measurable_fst)).prodMk
          (he.comp (measurable_snd.comp measurable_snd))))
  have hi : Integrable g ((terminal κ X a h).prod (terminal ν Y b k)) :=
    bounded_integrable hm (fun _ => hb _ _ _)
  rw [integral_prod _ hi]
  exact terminal_limit t r X
    (fun S _ n => terminalObserve (graph S) (profile ν S) Y b k
      (fun y l => f y n (readCounts H S l)))
    (fun _ n => ∫ p, f p.1 n (H.restrict (π := fun _ => ℕ) p.2) ∂terminal ν Y b k)
    (fun S _ n => finite_terminal_bound u v Y S _ (fun y _ => hb y n _))
    (fun _ n => terminal_limit u v Y (fun _ y => f y n) (fun y => f y n)
      (fun _ y => hb y n) (fun _ _ => tendsto_const_nhds))

end
end IsingLattice.Cylinder.Modified
