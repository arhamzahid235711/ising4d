import Ising4D.formal.TrailGeometry
import Ising4D.formal.ClusterInclusion

/-!
# A local path to a common root in two colours

A missed connection in the total needs a low component escaping the
local box. If every crossing meets a source component, the contact
with that component must itself fail the single-colour path test.

The deterministic comparison is also stable under zero extension
with a translated height function.
-/

namespace IsingCurrent.Trail

noncomputable section

open Detector Finset
open scoped Classical

variable {E F V W : Type*} {G : Bonds E V} {H : Bonds F W}

theorem pair_cover (G : Bonds E V) (r : V → ℕ) (hr : Height G r)
    (C : Cut) (a : V) (n m : Counts E) (h : Miss G (n+m) a r C.l C.R) :
    Miss G n a r C.M C.R ∨ Miss G m a r C.M C.R ∨ ¬Clear G r C a a n m := by
  obtain ⟨z,hz,haz,hno⟩ := h
  have hfar : ∃ y, C.R ≤ r y ∧ Joined G (n+m) z y := by
    by_contra h
    apply hno
    apply (joins_within_localCluster G (n+m) (fun _ => False) z a haz.symm).symm.relax
    intro e he
    right
    rcases he with he|he
    · exact Or.inl (fun p => h ⟨_,he.le,p⟩)
    · exact Or.inr (fun p => h ⟨_,he.le,p⟩)
  obtain ⟨y,hy,p⟩ := hfar
  obtain ⟨v,hv,pv⟩ := hit_upper G r hr _ _ z y C.v
    (hz.trans (C.lu.trans C.uv)) (C.vM.trans (C.MR.trans hy)) p
  obtain ⟨u,hu,pu⟩ := hit_lower G r hr _ _ v z C.u (hv.symm ▸ C.uv) (hz.trans C.lu) pv.symm
  have huv : Joins G (n+m) (belt G r C.l C.M) u v := by
    apply pu.symm.relax
    intro e he
    unfold belt below above at *
    have := C.lu
    have := C.vM
    omega
  by_contra ht
  push_neg at ht
  obtain ⟨w,pw,hw⟩ := ht.2.2 u v hu hv huv
  have hwm : r w ≤ C.M := by
    have hc : ClosedFor G (n+m) (belt G r C.l C.M) (fun z => r z ≤ C.M) := by
      intro e _ he
      unfold belt above at he
      omega
    exact (pw _ hc).mp (hu.symm ▸ C.uv.trans C.vM)
  have hl : Joins G (n+m) (above G r C.R) z w := by
    have hs (e) (he : above G r C.R e) : above G r C.v e := by
      unfold above at *
      have := C.vM.trans C.MR
      omega
    refine ((pv.relax (fun e he => Or.inr (hs e he))).trans
      (pu.relax (fun e he => Or.inl (Or.inr (hs e he))))).trans ?_
    apply pw.relax
    intro e he
    unfold belt above at *
    have := C.MR
    omega
  rcases hw with hw|hw
  · exact ht.1 ⟨w,hwm,hw,fun p => hno ((p.mono le_self_add).trans hl.symm)⟩
  · exact ht.2.1 ⟨w,hwm,hw,fun p => hno ((p.mono le_add_self).trans hl.symm)⟩

theorem localCluster_pad (s : Inclusion G H) (I : E → Prop) (K : F → Prop)
    (hi : ∀ e, K (s.edges e) ↔ I e) (N : Counts E) (a : V) :
    localCluster H (pad s.edges N) K (s.vertices a) =
      s.vertices '' localCluster G N I a := by
  have hc : ClosedFor H (pad s.edges N) K (· ∈ s.vertices '' localCluster G N I a) := by
    intro f hf hk
    by_cases hr : f ∈ Set.range s.edges
    · obtain ⟨e,rfl⟩ := hr
      rw [pad_image] at hf
      rw [s.left,s.right]
      simpa only [Set.mem_image, s.vertices.injective.eq_iff, exists_eq_right] using
        localCluster_closed G N I a e hf (mt (hi e).mpr hk)
    · rw [pad_out _ _ _ hr] at hf
      exact (lt_irrefl _ hf).elim
  apply Set.Subset.antisymm
  · exact fun _ h => (h _ hc).mp ⟨a,Joins.refl G N I a,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩ P hp
    have hq : ClosedFor G N I (fun x => P (s.vertices x)) := by
      intro e he hi'
      simpa only [s.left,s.right] using hp (s.edges e)
        (by rw [pad_image]; exact he) (mt (hi e).mp hi')
    exact hy _ hq

/-- A witness to clarity in the enlarged graph cannot leave the image
of the original vertices through a zero-padded edge. -/
theorem clear_pad (s : Inclusion G H) (d : V → ℕ) (r : W → ℕ)
    (hr : ∀ x, r (s.vertices x) = d x) (C : Cut)
    (a b : V) (n m : Counts E)
    (h : Clear H r C (s.vertices a) (s.vertices b) (pad s.edges n) (pad s.edges m)) :
    Clear G d C a b n m := by
  intro x y hx hy p
  have he := localCluster_pad s (belt G d C.l C.M) (belt H r C.l C.M)
    (by intro e; simp only [belt,below,above,s.left,s.right,hr]) (n+m) x
  rw [pad_add] at he
  have p' : s.vertices y ∈
      localCluster H (pad s.edges n + pad s.edges m) (belt H r C.l C.M) (s.vertices x) :=
    he.symm ▸ (show s.vertices y ∈ s.vertices '' localCluster G (n+m) (belt G d C.l C.M) x from
      ⟨y,p,rfl⟩)
  obtain ⟨z,pz,hz⟩ := h (s.vertices x) (s.vertices y)
    ((hr _).trans hx) ((hr _).trans hy) p'
  obtain ⟨w,pw,rfl⟩ := show z ∈ s.vertices '' localCluster G (n+m) (belt G d C.l C.M) x by
    rw [← he]
    exact pz
  refine ⟨w,pw,?_⟩
  simpa only [← mem_cluster,s.cluster_pad,Set.mem_image,s.vertices.injective.eq_iff,
    exists_eq_right] using hz

end
end IsingCurrent.Trail
