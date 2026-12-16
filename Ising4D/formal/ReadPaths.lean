import Ising4D.formal.ComponentTV

/-!
# Which paths can be read from explored current components?

Two count assignments that agree on all edges incident to an explored
component agree on every path test from its root. This includes tests
which ignore prescribed bonds or which examine only one colour.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

variable {R : Finset Site} {p q : Counts Edge × Counts Edge}

theorem joins_transfer {I : Edge → Prop} {a z : Site} {N M T : Counts Edge}
    (h : Joins latticeGraph N I a z)
    (he : ∀ e, (Joined latticeGraph T a (latticeGraph.left e) ∨
      Joined latticeGraph T a (latticeGraph.right e)) → 0 < N e → 0 < T e ∧ 0 < M e) :
    Joined latticeGraph T a z ∧ Joins latticeGraph M I a z := by
  have hp := (joins_iff_path _ _ _ _ _).mp h
  clear h
  induction hp with
  | refl => exact ⟨Joins.refl _ _ _ _,Joins.refl _ _ _ _⟩
  | tail _ h ih =>
    rcases h with ⟨e,hp,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · obtain ⟨ht,hm⟩ := he e (Or.inl ih.1) hp
      exact ⟨ih.1.trans (Joins.edge _ _ _ e ht (by simp)),ih.2.trans (Joins.edge _ _ _ e hm hi)⟩
    · obtain ⟨ht,hm⟩ := he e (Or.inr ih.1) hp
      exact ⟨ih.1.trans (Joins.edge _ _ _ e ht (by simp)).symm,
        ih.2.trans (Joins.edge _ _ _ e hm hi).symm⟩

theorem joins_agree (I : Edge → Prop) (a z : Site) {N M T : Counts Edge} (hn : N ≤ T)
    (he : ∀ e, (Joined latticeGraph T a (latticeGraph.left e) ∨
      Joined latticeGraph T a (latticeGraph.right e)) → N e = M e) :
    Joins latticeGraph N I a z ↔ Joins latticeGraph M I a z := by
  constructor
  · intro hp
    exact (joins_transfer (T := T) (M := M) hp fun e h he' =>
      ⟨he'.trans_le (hn e), (he e h) ▸ he'⟩).2
  · intro hp
    exact (joins_transfer (T := T) (M := N) hp fun e h he' =>
      have hN : 0 < N e := (he e h).symm ▸ he'
      ⟨hN.trans_le (hn e),hN⟩).2

theorem Agrees.sum (h : Agrees R p q) {a : Site} (ha : a ∈ R) (I : Edge → Prop) (z : Site) :
    Joins latticeGraph (p.1+p.2) I a z ↔ Joins latticeGraph (q.1+q.2) I a z :=
  joins_agree I a z le_rfl fun e he =>
    congrArg₂ (· + ·) (h a ha e he).1 (h a ha e he).2

theorem Agrees.first (h : Agrees R p q) {a : Site} (ha : a ∈ R) (I : Edge → Prop) (z : Site) :
    Joins latticeGraph p.1 I a z ↔ Joins latticeGraph q.1 I a z :=
  joins_agree I a z (show p.1 ≤ p.1+p.2 from le_self_add) fun e he => (h a ha e he).1

theorem Agrees.second (h : Agrees R p q) {a : Site} (ha : a ∈ R) (I : Edge → Prop) (z : Site) :
    Joins latticeGraph p.2 I a z ↔ Joins latticeGraph q.2 I a z :=
  joins_agree I a z (show p.2 ≤ p.1+p.2 from le_add_self) fun e he => (h a ha e he).2

def maskCounts (I : Edge → Prop) (n : Counts Edge) : Counts Edge :=
  fun e => if I e then 0 else n e

theorem maskCounts_measurable (I : Edge → Prop) : Measurable (maskCounts I) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : I e
  · simpa only [maskCounts,if_pos h] using
      (measurable_const : Measurable (fun _ : Counts Edge => (0 : ℕ)))
  · simpa only [maskCounts,if_neg h] using
      (measurable_pi_apply e : Measurable (fun n : Counts Edge => n e))

theorem maskCounts_joined (I : Edge → Prop) (n m : Counts Edge) (a z : Site) :
    Joined latticeGraph (maskCounts I n + maskCounts I m) a z ↔
      Joins latticeGraph (n+m) I a z := by
  constructor
  · intro h T ht
    apply h T
    intro e he _
    have hi : ¬ I e := fun hi => by simp [maskCounts,hi] at he
    simp only [Pi.add_apply,maskCounts,if_neg hi] at he
    exact ht e he hi
  · intro h T ht
    apply h T
    intro e he hi
    exact ht e (by simpa only [Pi.add_apply,maskCounts,if_neg hi] using he) (by simp)

theorem joins_measurable (I : Edge → Prop) (a z : Site) :
    MeasurableSet {p : Counts Edge × Counts Edge | Joins latticeGraph (p.1+p.2) I a z} := by
  have ht := (avoid_measurable a z).compl.preimage
    ((maskCounts_measurable I).prodMap (maskCounts_measurable I))
  have he : {p : Counts Edge × Counts Edge | Joins latticeGraph (p.1+p.2) I a z} =
      Prod.map (maskCounts I) (maskCounts I) ⁻¹' (avoid a z)ᶜ := by
    ext ⟨n,m⟩
    simp only [Set.mem_setOf,Set.mem_preimage,Set.mem_compl_iff,Prod.map_apply,avoid,
      not_not,maskCounts_joined]
  rw [he]
  exact ht

def visits (a z : Site) : Set (Counts Edge) := {n | Joined latticeGraph n a z}

theorem visits_measurable (a z : Site) : MeasurableSet (visits a z) := by
  have ht := (joins_measurable (fun _ => False) a z).preimage
    (measurable_id.prodMk (measurable_const : Measurable (fun _ : Counts Edge => (0 : Counts Edge))))
  have he : visits a z = (fun n => (n,(0 : Counts Edge))) ⁻¹'
      {p | Joins latticeGraph (p.1+p.2) (fun _ => False) a z} := by
    ext n
    simp only [visits,Set.mem_setOf,Set.mem_preimage,add_zero]
  rw [he]
  exact ht

theorem reads_visits (a z : Site) :
    ReadsComponents {a} (visits a z ×ˢ Set.univ) := by
  intro p q h
  exact and_congr (h.first (Finset.mem_singleton_self a) (fun _ => False) z) Iff.rfl

theorem reads_joined (a z : Site) :
    ReadsComponents {a} {p | Joined latticeGraph (p.1+p.2) a z} :=
  fun _ _ h => h.sum (Finset.mem_singleton_self a) (fun _ => False) z

end
end IsingLattice.Cylinder
