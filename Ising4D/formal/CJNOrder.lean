import Ising4D.formal.ManyVisit

/-!
# A single order for each terminal pairing

The walk around a terminal circuit depends on the labels, and never
on their assigned sites. Thus one order of the markers works jointly
for all assignments ending in the same pairing, including repeats.
-/

namespace IsingCurrent.CJN.Links

open Finset
open scoped Classical
noncomputable section

variable {L V : Type*}

def pathValue (G : V → V → ℝ) : List V → V → V → ℝ
  | [], x, y => G x y
  | z::zs, x, y => G x z * pathValue G zs z y

theorem path_nonneg {G : V → V → ℝ} (hg : ∀ x y, 0 ≤ G x y) (u : List V) (x y : V) :
    0 ≤ pathValue G u x y := by
  induction u generalizing x with
  | nil => exact hg _ _
  | cons z zs ih =>
    rw [pathValue]
    exact mul_nonneg (hg _ _) (ih _)

variable [DecidableEq L] {M F : Family L} {i j : L}
variable {Φ : Jet V} {G : V → V → ℝ}

theorem Circuit.walk (c : Circuit M F i j) (h : Inputs Φ G) :
    ∃ u : List (Finset L), u.Nodup ∧ u.toFinset = M ∧
      ∀ (ξ : L → V) (ω : Finset L → V), (∀ A ∈ M, ∀ z ∈ A, ξ z = ω A) →
        (∏ A ∈ F, block Φ ξ A) = pathValue G (u.map ω) (ξ i) (ξ j) := by
  generalize hn : M.card = n
  induction n using Nat.strong_induction_on generalizing M F i j with
  | h n ih =>
    rcases c.first with ⟨rfl,rfl⟩|⟨k,l,hik,hkl,hf,hm,hc⟩
    · refine ⟨[],by simp,rfl,fun ξ _ _ => ?_⟩
      rw [prod_singleton,block_pair h _ c.ne]
      rfl
    · have hk := card_erase_add_one hm
      obtain ⟨u,hu,hs,he⟩ := ih (M.erase {k,l}).card (by omega) hc rfl
      have hne : ({k,l} : Finset L) ∉ u := by
        rw [← List.mem_toFinset,hs]
        exact not_mem_erase _ _
      refine ⟨{k,l}::u,hu.cons hne,?_,fun ξ ω hp => ?_⟩
      · rw [List.toFinset_cons,hs,insert_erase hm]
      · rw [← mul_prod_erase F _ hf,block_pair h _ hik,he ξ ω
          (fun B hb => hp B (mem_erase.mp hb).2),List.map_cons,pathValue,
          hp _ hm k (mem_insert_self _ _),
          hp _ hm l (mem_insert_of_mem (mem_singleton_self _))]

variable {p : ℕ}

/-- Extend an assignment arbitrarily to coordinates that are not markers. -/
def assign (a : V) (z : Fin p → V) (A : Finset (Label p)) : V :=
  if h : ∃ i : Fin p, tag (some i) = A then z h.choose else a

theorem assign_tag (a : V) (z : Fin p → V) (i : Fin p) :
    assign a z (tag (some i)) = z i := by
  have he : ∃ j : Fin p, tag (some j) = tag (some i) := ⟨i,rfl⟩
  rw [assign,dif_pos he]
  let j := he.choose
  have hs : tag (some j) = tag (some i) := he.choose_spec
  have hm : (some j,false) ∈ tag (some i) := by
    rw [← hs]
    exact mem_insert_self _ _
  exact congrArg z (by simpa [tag] using hm)

theorem assign_support (a : V) (z : Fin p → V) (K : Set V) :
    (∀ v ∈ (labels p).toList.map (assign a z), v ∈ K) ↔ ∀ i, z i ∈ K := by
  simp [labels,assign_tag]

theorem order_equiv (u : List (Finset (Label p))) (hu : u.Nodup)
    (hs : u.toFinset = labels p) :
    ∃ π : Equiv.Perm (Fin p), u = List.ofFn (fun i => tag (some (π i))) := by
  have hn : u.length = p := by
    rw [← List.toFinset_card_of_nodup hu,hs,labels_card]
  let t : Fin p → Finset (Label p) := fun i => u.get (Fin.cast hn.symm i)
  have ht : u = List.ofFn t := (List.ofFn_get u).symm.trans (List.ofFn_congr hn u.get)
  have hti : Function.Injective t := by
    intro i j he
    have hw := hu.get_inj_iff.mp he
    exact Fin.ext (congrArg (@Fin.val u.length) hw)
  have hmem (i) : ∃ j, tag (some j) = t i := by
    have h : t i ∈ labels p := by rw [← hs,List.mem_toFinset]; exact u.get_mem _
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    exact ⟨j,hj⟩
  choose f hf using hmem
  have hfi : Function.Injective f := fun i j h =>
    hti ((hf i).symm.trans ((congrArg (fun u => tag (some u)) h).trans (hf j)))
  let π := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,rfl⟩)
  exact ⟨π,ht.trans (congrArg List.ofFn (funext fun i => (hf i).symm))⟩

theorem order_sites (a : V) (z : Fin p → V) (π : Equiv.Perm (Fin p)) :
    (List.ofFn fun i => tag (some (π i))).map (assign a z) = List.ofFn (fun i => z (π i)) := by
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun _ => assign_tag _ _ _)

end
end IsingCurrent.CJN.Links
