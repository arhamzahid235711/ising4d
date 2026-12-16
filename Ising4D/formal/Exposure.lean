import Ising4D.formal.Cluster

/-!
# Marked exchange between the two exposed components

Consider two disjoint pairs of labelled terminals, where disjointness is
imposed on the components in the sum. The mass with o in the x component
can be evaluated by first exposing that component, or by first exposing
the a component and then taking a one-visit mass on its complement.
The proof switches the mark while retaining the entire uncoloured total.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V] [Fintype V]

/-- If the first two labels of a four-source total are connected, so are
the other two. -/
theorem four_source_complement (G : Bonds E V) (N : Counts E) (a z x y : V)
    (hN : G.boundary N = pair a z + pair x y) (haz : Joined G N a z) :
    Joined G N x y := by
  by_contra hxy
  have he := (four_component G N a z x y hN).2 hxy
  by_cases h : Joined G N y a
  · exact (he.mp h) (h.trans haz)
  · exact h (he.mpr fun h' => h (h'.trans haz.symm))

/-- First expose the component containing x and the mark. -/
theorem marked_first (G : Bonds E V) (J : E → ℝ) (x y a z o : V) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (pair x y) (pair a z)
      (fun N => Joined G N x o ∧ ¬ Joined G N x a) =
    ∑ K : Set V, (if o ∈ K then clusterMass G J x y K else 0) * remaining G J K a z := by
  rw [eventMass_by_cluster _ _ _ _ x]
  refine sum_congr rfl fun K _ => ?_
  by_cases ho : o ∈ K
  · rw [if_pos ho]
    refine Eq.trans ?_ (eventMass_expose G J (pair x y) x a z hJ K)
    refine eventMass_congr _ _ _ _ fun n m _ _ => ?_
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1, (show o ∈ cluster G (n+m) x from h.1.symm ▸ ho), h.2⟩⟩
  · rw [if_neg ho, zero_mul]
    refine eventMass_zero _ _ _ _ fun n m _ _ h => ?_
    exact ho (h.1 ▸ (show o ∈ cluster G (n+m) x from h.2.1))

/-- At a fixed a component, switch x,o and expose the two residual pairs
successively. The factor involving o,y arises while the swapped source is
still present in the first current. -/
theorem marked_second (G : Bonds E V) (J : E → ℝ) (x y a z o : V)
    (hJ : ∀ e, 0 ≤ J e) (K : Set V) :
    eventMass G J (pair a z) (pair x y)
      (fun N => cluster G N a = K ∧ Joined G N x o ∧ ¬ Joined G N x a) =
    clusterMass G J a z K * remaining G J K x o * remaining G J K o y := by
  by_cases hz : z ∈ K
  swap
  · have hw : clusterMass G J a z K = 0 := by
      by_contra h
      exact hz (clusterMass_support _ _ _ _ _ h).2
    rw [hw, zero_mul, zero_mul]
    refine eventMass_zero _ _ _ _ fun n m hn _ h => ?_
    have haz : z ∈ cluster G (n+m) a := (source_joined G n a z hn).mono le_self_add
    exact hz (h.1 ▸ haz)
  by_cases hx : x ∈ K
  · rw [remaining_of_deleted G J K x o (Or.inl hx), mul_zero, zero_mul]
    refine eventMass_zero _ _ _ _ fun n m _ _ h => ?_
    have hax : x ∈ cluster G (n+m) a := h.1.symm ▸ hx
    exact h.2.2 (Joins.symm hax)
  have haz (N) (hK : cluster G N a = K) : Joined G N a z :=
    show z ∈ cluster G N a from hK.symm ▸ hz
  have hax (N) (hK : cluster G N a = K) : ¬ Joined G N a x :=
    fun h => hx (hK ▸ (show x ∈ cluster G N a from h))
  let P := fun N => cluster G N a = K ∧ Joined G N x o ∧ ¬ Joined G N x a
  let D := pair a z + pair x o
  have sw : eventMass G J (pair a z) (pair x y) P =
      eventMass G J D (pair o y) P := by
    have s := fixed_edge_switch G J J (fun _ => False) (pair a z) (pair x y) (pair x o)
      P (fun _ _ => 1) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
      (fun N h => movable_of_joins G N _ x o h.2.1)
    have hxy : pair x y + pair x o = pair o y := by rw [pair_comm x y, pair_chain, pair_comm]
    rw [hxy] at s
    exact s
  have h1 : eventMass G J D (pair o y) P =
      eventMass G J D 0 (fun N => cluster G N a = K) * remaining G J K o y := by
    rw [← eventMass_expose G J D a o y hJ K]
    refine eventMass_congr _ _ _ _ fun n m hn hm => ?_
    have hD : G.boundary (n+m) = pair a z + pair x y := by
      rw [Bonds.boundary_add, hn, hm, show D = pair a z + pair x o from rfl, add_assoc, pair_chain]
    have hoy := (source_joined G m o y hm).mono (show m ≤ n+m from le_add_self)
    constructor
    · exact fun h => ⟨h.1,fun ha => h.2.2 (h.2.1.trans ha.symm)⟩
    · rintro ⟨hk,_⟩
      have hxy := four_source_complement G (n+m) a z x y hD (haz _ hk)
      exact ⟨hk,hxy.trans hoy.symm,fun ha => hax _ hk ha.symm⟩
  have h2 : eventMass G J D 0 (fun N => cluster G N a = K) =
      clusterMass G J a z K * remaining G J K x o := by
    rw [clusterMass, ← eventMass_expose G J (pair a z) a x o hJ K, eventMass_pair]
    refine eventMass_congr _ _ _ _ fun n m hn hm => ?_
    have hD : G.boundary (n+m) = pair a z + pair x o := by
      rw [Bonds.boundary_add, hn, hm, add_zero]
    exact ⟨fun hk => ⟨⟨hk, hax _ hk⟩, four_source_complement G _ a z x o hD (haz _ hk)⟩,
      fun h => h.1.1⟩
  exact sw.trans (h1.trans (congrArg (· * remaining G J K o y) h2))

/-- The marked double exposure formula. -/
theorem marked_exchange (G : Bonds E V) (J : E → ℝ) (x y a z o : V)
    (hJ : ∀ e, 0 ≤ J e) :
    (∑ K : Set V, (if o ∈ K then clusterMass G J x y K else 0) * remaining G J K a z) =
    ∑ L : Set V, clusterMass G J a z L * remaining G J L x o * remaining G J L o y := by
  rw [← marked_first _ _ _ _ _ _ _ hJ, eventMass_swap, eventMass_by_cluster G J _ _ a]
  exact sum_congr rfl fun L _ => marked_second G J x y a z o hJ L

end
end IsingCurrent
