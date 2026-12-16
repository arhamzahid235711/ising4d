import Ising4D.formal.BridgeMass
import Ising4D.formal.ReadPaths

/-!
# Oriented bridge events for actual free lattice currents

The off-bond connectivity test is determined by a finite list of
explored components. Its mass therefore converges by the same
uniform tail estimate as the other explored-component tests.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

variable {β : ℝ}

/-- The total count on the bond must be in R. For a support bridge
R selects all positive counts. For a one-copy bridge it selects 1. -/
def bridgeEvent (e : Edge) (a x u v : Site) (R : ℕ → Prop) :
    Set (Counts Edge × Counts Edge) :=
  {p | R ((p.1+p.2) e) ∧ BridgeCut latticeGraph e a x u v (p.1+p.2)}

theorem bridgeEvent_measurable (e : Edge) (a x u v : Site) (R : ℕ → Prop) :
    MeasurableSet (bridgeEvent e a x u v R) := by
  have hm : Measurable (fun p : Counts Edge × Counts Edge => (p.1 e,p.2 e)) :=
    ((measurable_pi_apply e).comp measurable_fst).prodMk
      ((measurable_pi_apply e).comp measurable_snd)
  have hc := (Set.to_countable {q : ℕ × ℕ | R (q.1+q.2)}).measurableSet.preimage hm
  exact hc.inter ((joins_measurable (· = e) a u).inter
    ((joins_measurable (· = e) v x).inter (joins_measurable (· = e) a v).compl))

theorem bridgeEvent_reads (e : Edge) (a x u v : Site) (R : ℕ → Prop) :
    ReadsComponents {a,v,latticeGraph.left e} (bridgeEvent e a x u v R) := by
  intro p q h
  have ha : a ∈ ({a,v,latticeGraph.left e} : Finset Site) := by simp
  have hv : v ∈ ({a,v,latticeGraph.left e} : Finset Site) := by simp
  have he := h (latticeGraph.left e) (by simp) e (Or.inl (Joins.refl _ _ _ _))
  have hc : (p.1+p.2) e = (q.1+q.2) e := congrArg₂ (· + ·) he.1 he.2
  exact and_congr (by rw [hc]) (and_congr (h.sum ha (· = e) u)
    (and_congr (h.sum hv (· = e) x) (not_congr (h.sum ha (· = e) v))))

theorem padded_bridge (hβ : 0 ≤ β) (S : Finset Site) (e : bonds S) (a x u v : Site)
    (R : ℕ → Prop) :
    (padded β (pair a x) 0 S).real (bridgeEvent (label S e) a x u v R) =
      eventMass (graph S) (fun _ => β) (pair a x) 0
        (fun N => R (N e) ∧ BridgeCut (graph S) e a x u v N) := by
  rw [padded_real hβ]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  simp only [onTotal,padPair,bridgeEvent,Set.mem_setOf_eq,← pad_add,pad_image,
    BridgeCut,joins_padded,(label S).injective.eq_iff]

theorem bridge_limit (hβ : 0 ≤ β) (hs : Summable (G β))
    (e : Edge) (a x u v : Site) (ho : Oriented latticeGraph e u v)
    (R : ℕ → Prop) (c : ℝ)
    (hf : ∀ (S : Finset Site) (f : bonds S), Oriented (graph S) f u v →
      eventMass (graph S) (fun _ => β) (pair a x) 0
        (fun N => R (N f) ∧ BridgeCut (graph S) f a x u v N) =
        c * disconnection (graph S) (fun _ => β) a u v x) :
    ((measure β (pair a x)).prod (measure β 0)).real (bridgeEvent e a x u v R) =
      c * J β a u v x := by
  refine tendsto_nhds_unique (component_tendsto hβ hs (supported_pair a x) 0
    (bridgeEvent_reads e a x u v R)) ?_
  refine ((disconnection_tendsto hβ a u v x).const_mul c).congr' ?_
  filter_upwards [eventually_window {e}] with S hS
  have he := hS (Finset.mem_singleton_self e)
  let f : bonds S := ⟨e.val,mem_window.mp he⟩
  have heq : label S f = e := rfl
  rw [← heq,padded_bridge hβ S f a x u v R]
  exact (hf S f ho).symm

/-- Eq. (onepiv) at a fixed terminal on the infinite lattice. -/
theorem support_bridge (hβ : 0 ≤ β) (hs : Summable (G β))
    (e : Edge) (a x u v : Site) (ho : Oriented latticeGraph e u v) :
    ((measure β (pair a x)).prod (measure β 0)).real (bridgeEvent e a x u v (0 < ·)) =
      Real.sinh β * Real.cosh β * J β a u v x :=
  bridge_limit hβ hs e a x u v ho _ _
    fun S f hf => support_bridge_mass (graph S) (fun _ => β) f a x u v hf

theorem one_bridge (hβ : 0 ≤ β) (hs : Summable (G β))
    (e : Edge) (a x u v : Site) (ho : Oriented latticeGraph e u v) :
    ((measure β (pair a x)).prod (measure β 0)).real (bridgeEvent e a x u v (· = 1)) =
      β * J β a u v x :=
  bridge_limit hβ hs e a x u v ho _ _
    fun S f hf => one_bridge_mass (graph S) (fun _ => β) f a x u v hf

end
end IsingLattice.Cylinder
