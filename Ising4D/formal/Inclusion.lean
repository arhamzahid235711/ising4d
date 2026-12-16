import Ising4D.formal.Domination

/-!
# Adding isolated sites and zero-strength edges

A finite collection of bonds can be embedded into a larger collection.
Couplings extend by zero, as do the source bits. This preserves the full
source sum even for infinitely many ambient *vertices*. It lets us use the
same endpoints when taking free boundary limits.
-/

namespace IsingCurrent
noncomputable section
open CurrentSwitch Finset Function

variable {E F V W' : Type*}

/-- Edge and vertex embeddings and preservation of the two chosen ends. -/
structure Inclusion (G : Bonds E V) (H : Bonds F W') where
  edges : E ↪ F
  vertices : V ↪ W'
  left : ∀ e, H.left (edges e) = vertices (G.left e)
  right : ∀ e, H.right (edges e) = vertices (G.right e)

def pad {α β L : Type*} [Zero L] (i : α ↪ β) (f : α → L) : β → L :=
  extend i f 0

@[simp] theorem pad_image {α β L : Type*} [Zero L] (i : α ↪ β) (f : α → L) (a : α) :
    pad i f (i a) = f a := i.injective.extend_apply f 0 a

theorem pad_out {α β L : Type*} [Zero L] (i : α ↪ β) (f : α → L)
    (b : β) (hb : b ∉ Set.range i) : pad i f b = 0 :=
  extend_apply' (f := i) f (0 : β → L) b hb

theorem pad_injective {α β L : Type*} [Zero L] (i : α ↪ β) :
    Injective (pad (L := L) i) := by
  intro f g h
  funext a
  simpa using congrFun h (i a)

theorem pad_eq {α β L : Type*} [Zero L] (i : α ↪ β) (f : α → L) (g : β → L)
    (he : ∀ a, g (i a) = f a) (ho : ∀ b ∉ Set.range i, g b = 0) :
    pad i f = g := by
  funext b
  by_cases hb : b ∈ Set.range i
  · obtain ⟨a,rfl⟩ := hb
    rw [pad_image, he]
  · rw [pad_out _ _ _ hb, ho b hb]

@[simp] theorem pad_zero {α β L : Type*} [Zero L] (i : α ↪ β) :
    pad i (0 : α → L) = 0 :=
  pad_eq _ _ _ (fun _ => rfl) (fun _ _ => rfl)

theorem pad_add {α β L : Type*} [AddZeroClass L] (i : α ↪ β) (f g : α → L) :
    pad i (f + g) = pad i f + pad i g := by
  apply pad_eq
  · simp
  · intro b hb
    simp only [Pi.add_apply, pad_out _ _ _ hb, add_zero]

variable [DecidableEq V] [DecidableEq W']

@[simp] theorem pad_site (i : V ↪ W') (x : V) :
    pad i (site x) = site (i x) := by
  apply pad_eq
  · simp [site]
  · intro b hb
    have h : b ≠ i x := fun h => hb ⟨x,h.symm⟩
    simp [site,h]

@[simp] theorem pad_pair (i : V ↪ W') (x y : V) :
    pad i (pair x y) = pair (i x) (i y) := by
  simp [pair, pad_add]

variable [Fintype E] [Fintype F] {G : Bonds E V} {H : Bonds F W'}

theorem weight_pad (i : E ↪ F) (J : E → ℝ) (n : Counts E) :
    weight (pad i J) (pad i n) = weight J n := by
  symm
  apply Fintype.prod_of_injective i i.injective
  · intro b hb
    simp [pad_out i n b hb]
  · simp

namespace Inclusion

variable (s : Inclusion G H)

theorem boundary_pad (n : Counts E) :
    H.boundary (pad s.edges n) = pad s.vertices (G.boundary n) := by
  symm
  apply pad_eq
  · intro v
    simp only [Bonds.boundary, Bonds.inc, sum_filter]
    symm
    apply Fintype.sum_of_injective s.edges s.edges.injective
    · intro b hb
      simp [pad_out s.edges n b hb]
    · simp [s.left, s.right]
  · intro v hv
    refine sum_eq_zero fun e he => ?_
    have he' : e ∉ Set.range s.edges := by
      rintro ⟨a,rfl⟩
      rcases (Bonds.mem_inc _ _ _).mp he with hl | hr
      · exact hv ⟨_,(s.left a).symm.trans hl.symm⟩
      · exact hv ⟨_,(s.right a).symm.trans hr.symm⟩
    rw [pad_out _ _ _ he', Nat.cast_zero]

theorem mass_pad (J : E → ℝ) (A : Bits V) (n : Counts E) :
    mass H (pad s.edges J) (pad s.vertices A) (pad s.edges n) =
      mass G J A n := by
  have h : H.boundary (pad s.edges n) = pad s.vertices A ↔ G.boundary n = A := by
    rw [s.boundary_pad n, (pad_injective s.vertices).eq_iff]
  unfold mass
  by_cases he : G.boundary n = A
  · rw [if_pos (h.mpr he), if_pos he, weight_pad]
  · rw [if_neg (mt h.mp he), if_neg he]

theorem Z_pad (J : E → ℝ) (A : Bits V) :
    Z H (pad s.edges J) (pad s.vertices A) = Z G J A := by
  unfold Z
  rw [← (pad_injective s.edges).tsum_eq]
  · exact tsum_congr (s.mass_pad J A)
  · intro n hn
    have hw : weight (pad s.edges J) n ≠ 0 := by
      intro h
      apply hn
      simp [mass,h]
    refine ⟨n ∘ s.edges, pad_eq _ _ _ (fun _ => rfl) ?_⟩
    intro e he
    exact weight_supported _ _ hw _ (pad_out _ _ _ he)

theorem correlation_pad (J : E → ℝ) (A : Bits V) :
    correlation H (pad s.edges J) (pad s.vertices A) = correlation G J A := by
  unfold correlation
  have h := s.Z_pad J 0
  rw [pad_zero] at h
  rw [s.Z_pad, h]

theorem correlation_le (J : E → ℝ) (K : F → ℝ) (A : Bits V)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ f, 0 ≤ K f) (hJK : ∀ e, J e ≤ K (s.edges e)) :
    correlation G J A ≤ correlation H K (pad s.vertices A) := by
  rw [← s.correlation_pad J A]
  apply correlation_mono_strengths
  · intro f
    by_cases hf : f ∈ Set.range s.edges
    · obtain ⟨e,rfl⟩ := hf
      rw [pad_image]
      exact hJ e
    · rw [pad_out _ _ _ hf]
  · intro f
    by_cases hf : f ∈ Set.range s.edges
    · obtain ⟨e,rfl⟩ := hf
      rw [pad_image]
      exact hJK e
    · rw [pad_out _ _ _ hf]
      exact hK f

end Inclusion
end
end IsingCurrent
