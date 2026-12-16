import Ising4D.formal.MirrorOrder
import Ising4D.formal.FreeLimit

/-!
# Passing the reflection comparison to the free lattice

A mirror preserving nearest-neighbour adjacency acts on the finite
set of oriented bond labels by reflecting and, if necessary, reversing
each label. For each term in the directed supremum, enlarge the volume
to its union with its image. This avoids any boundary condition on the
plane and works also at criticality.
-/

namespace IsingLattice
noncomputable section
open CurrentSwitch IsingCurrent Finset

structure LatticeMirror extends Mirror Site where
  bond : ∀ x i, Forward (reflect x) (reflect (x + step i)) ∨
                  Forward (reflect (x + step i)) (reflect x)
  side : ∀ x i, toMirror.Allowed x (x + step i)

namespace LatticeMirror
variable (R : LatticeMirror) {S : Finset Site}

def Closed (S : Finset Site) : Prop := ∀ x ∈ S, R.reflect x ∈ S

def onSet (h : R.Closed S) : Mirror S where
  reflect x := ⟨R.reflect x, h _ x.property⟩
  height x := R.height x
  twice x := Subtype.ext (R.twice x)
  neg x := R.neg x
  plane x hx := Subtype.ext (R.plane x hx)

theorem onSet_allowed (h : R.Closed S) (e : bonds S) :
    (R.onSet h).Allowed ((spinGraph S).left e) ((spinGraph S).right e) := by
  obtain ⟨i, hi⟩ := (mem_bonds.mp e.property).2
  have hm := R.side e.val.1 i
  rw [← hi] at hm
  rcases hm with h₀|h₀|h₀
  · exact Or.inl h₀
  · exact Or.inr (Or.inl h₀)
  · exact Or.inr (Or.inr (Subtype.ext h₀))

def Image (e f : bonds S) : Prop :=
  (R.reflect e.val.1 = f.val.1 ∧ R.reflect e.val.2 = f.val.2) ∨
  (R.reflect e.val.1 = f.val.2 ∧ R.reflect e.val.2 = f.val.1)

theorem exists_image (h : R.Closed S) (e : bonds S) : ∃ f, R.Image e f := by
  obtain ⟨⟨hl, hr⟩, i, hi⟩ := mem_bonds.mp e.property
  have hm := R.bond e.val.1 i
  rw [← hi] at hm
  rcases hm with hf|hf
  · exact ⟨⟨(R.reflect e.val.1, R.reflect e.val.2),
      mem_bonds.mpr ⟨⟨h _ hl,h _ hr⟩,hf⟩⟩, Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(R.reflect e.val.2, R.reflect e.val.1),
      mem_bonds.mpr ⟨⟨h _ hr,h _ hl⟩,hf⟩⟩, Or.inr ⟨rfl,rfl⟩⟩

theorem image_unique {e f g : bonds S} (hf : R.Image e f) (hg : R.Image e g) : f = g := by
  have ha := forward_asymm (mem_bonds.mp f.property).2
  have hb := (mem_bonds.mp g.property).2
  rcases hf with ⟨a,b⟩|⟨a,b⟩ <;> rcases hg with ⟨c,d⟩|⟨c,d⟩
  · exact Subtype.ext (Prod.ext (a.symm.trans c) (b.symm.trans d))
  · exact (ha (by rw [← a,← b,c,d]; exact hb)).elim
  · exact (ha (by rw [← a,← b,c,d]; exact hb)).elim
  · exact Subtype.ext (Prod.ext (b.symm.trans d) (a.symm.trans c))

theorem image_symm {e f : bonds S} (hf : R.Image e f) : R.Image f e := by
  rcases hf with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨by rw [← a,R.twice _],by rw [← b,R.twice _]⟩
  · exact Or.inr ⟨by rw [← b,R.twice _],by rw [← a,R.twice _]⟩

theorem symmetric (h : R.Closed S) (β : ℝ) :
    (R.onSet h).Symmetric (spinGraph S) (fun _ => β) := by
  choose f hf using R.exists_image h
  have ht : Function.Involutive f :=
    fun e => R.image_unique (hf (f e)) (R.image_symm (hf e))
  intro σ
  refine Fintype.sum_equiv (Function.Involutive.toPerm _ ht) _ _ fun e => ?_
  let r := (R.onSet h).reflect
  let l := (spinGraph S).left
  let q := (spinGraph S).right
  change β * (sign (σ (r (l e))) * sign (σ (r (q e)))) =
    β * (sign (σ (l (f e))) * sign (σ (q (f e))))
  rcases hf e with ⟨a,b⟩|⟨a,b⟩
  · rw [show r (l e) = l (f e) from Subtype.ext a,
        show r (q e) = q (f e) from Subtype.ext b]
  · rw [show r (l e) = q (f e) from Subtype.ext a,
        show r (q e) = l (f e) from Subtype.ext b, mul_comm (sign _)]

theorem finite (h : R.Closed S) {β : ℝ} (hβ : 0 ≤ β)
    {x y : Site} (hx : x ∈ S) (hy : y ∈ S) (h₁ : 0 ≤ R.height x) (h₂ : 0 ≤ R.height y) :
    finiteCorr S β (pair x (R.reflect y)) ≤ finiteCorr S β (pair x y) := by
  rw [twoPoint_spin S β ⟨x,hx⟩ ⟨_,h _ hy⟩, twoPoint_spin S β ⟨x,hx⟩ ⟨y,hy⟩,
    twoPoint_current, twoPoint_current]
  exact (R.onSet h).comparison (spinGraph S) (fun _ => hβ) (R.symmetric h β)
    (R.onSet_allowed h) (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) h₁ h₂

theorem close (S : Finset Site) : ∃ T, S ⊆ T ∧ R.Closed T := by
  refine ⟨S ∪ S.image R.reflect, subset_union_left, ?_⟩
  intro x hx
  rcases mem_union.mp hx with hs|hs
  · exact mem_union_right _ (mem_image_of_mem R.reflect hs)
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    rw [R.twice _]
    exact mem_union_left _ hy

theorem compare {β : ℝ} (hβ : 0 ≤ β) {x y : Site}
    (h₁ : 0 ≤ R.height x) (h₂ : 0 ≤ R.height y) :
    freeCorr β (pair x (R.reflect y)) ≤ freeCorr β (pair x y) := by
  apply ciSup_le
  intro S
  obtain ⟨T, ht, h⟩ := R.close (insert x (insert y S))
  have hst : S ⊆ T := fun z hz => ht (mem_insert_of_mem (mem_insert_of_mem hz))
  exact (finiteCorr_mono hst hβ le_rfl _).trans ((R.finite h hβ
    (ht (mem_insert_self _ _)) (ht (mem_insert_of_mem (mem_insert_self _ _))) h₁ h₂).trans
      (finiteCorr_le T hβ _))

theorem origin {β : ℝ} (hβ : 0 ≤ β) (h₁ : 0 ≤ R.height 0)
    {y : Site} (h₂ : 0 ≤ R.height y) : G β (R.reflect y) ≤ G β y :=
  R.compare hβ h₁ h₂

end LatticeMirror
end
end IsingLattice
