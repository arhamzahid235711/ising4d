import Ising4D.formal.CJNAssignment
import Ising4D.formal.CJNCircuit
import Ising4D.formal.ChainPower

/-!
# The exact weighted value of a terminal circuit

Hold one connected pairing fixed, before summing any mark locations.
The first marker is determined by labels alone. Removing it gives the
same recursion as the ordinary chain kernel, with one fewer marker.
This is why the weighted bound pays no second permutation factor.
-/

namespace IsingCurrent.CJN.Links

open Finset
open scoped Classical
noncomputable section

variable {L V E : Type*}

abbrev Labelling (L V : Type*) := (Finset L → V) → L → V

structure Places (M : Family L) (i j : L) (a y : V) (ξ : Labelling L V) : Prop where
  start : ∀ ω, ξ ω i = a
  finish : ∀ ω, ξ ω j = y
  marks : ∀ ω A, A ∈ M → ∀ u ∈ A, ξ ω u = ω A

variable [DecidableEq L]
variable {M F : Family L} {i j k l : L} {a y : V} {ξ : Labelling L V}

theorem Places.step (h : Places M i j a y ξ) (hm : ({k,l} : Finset L) ∈ M) (z : V) :
    Places (M.erase {k,l}) l j z y (fun ω => ξ (Function.update ω {k,l} z)) := by
  constructor
  · intro ω
    rw [h.marks _ _ hm _ (mem_insert_of_mem (mem_singleton_self l)),Function.update_self]
  · intro ω
    exact h.finish _
  · intro ω A ha u hu
    rw [h.marks _ A (mem_erase.mp ha).2 _ hu,Function.update_of_ne (mem_erase.mp ha).1]

variable [Fintype L] [Fintype E] [Fintype V] [DecidableEq V]
variable {Φ : Jet V} {G : Bonds E V} {J : E → ℝ}

theorem circuit_mass (h : Inputs Φ (fun x y => correlation G J (pair x y)))
    (b : V) (P : Finset V) (w : V → ℝ) (c : Circuit M F i j) (hp : Places M i j a y ξ) :
    mass (weight b P w M) (fun ω => block Φ (ξ ω)) F = chainPower G J P w M.card a y := by
  generalize hn : M.card = n
  induction n using Nat.strong_induction_on generalizing M F i j a ξ with
  | h n ih =>
    rcases c.first with ⟨rfl,rfl⟩|⟨k,l,hik,hkl,hf,hm,hc⟩
    · rw [← hn,card_empty,chainPower_zero,mass,sum_empty,prod_singleton,
        block_pair h _ c.ne,hp.start,hp.finish]
    · have hk := card_erase_add_one hm
      rw [← hn,← hk,chainPower_succ,mass,sum_site b P w M _ hm]
      refine sum_congr rfl fun z _ => ?_
      have ht := ih (M.erase {k,l}).card (by omega) hc (hp.step hm z) rfl
      rw [← ht,mass,mul_assoc]
      apply congrArg (w z * ·)
      rw [mul_sum]
      refine sum_congr rfl fun ω _ => ?_
      rw [← mul_prod_erase F _ hf,block_pair h _ hik,hp.start,
        hp.marks _ _ hm _ (mem_insert_self k _),Function.update_self,mul_left_comm]

omit [Fintype L] in
theorem Matching.legs_card (hm : Matching M) : (legs M).card = 2*M.card := by
  have he : (legs M).card = ∑ _A ∈ M, 2 := by
    rw [legs,card_biUnion hm.even.disjoint]
    exact sum_congr rfl fun A h => hm.pairs A h
  rw [he,sum_const,smul_eq_mul,mul_comm]

omit [Fintype L] in
theorem Matching.initial_cost (hm : Matching M) (hne : i ≠ j)
    (hd : Disjoint ({i,j} : Finset L) (legs M)) :
    cost (legs (insert {i,j} M)) = ((2*M.card+1).factorial : ℝ) := by
  have hc : ({i,j} : Finset L).card = 2 := card_eq_two.mpr ⟨i,j,hne,rfl⟩
  rw [cost,legs_insert,card_union_of_disjoint hd,hc,hm.legs_card,
    show 2+2*M.card-1 = 2*M.card + 1 by omega]

theorem coefficient_chain (h : Inputs Φ (fun x y => correlation G J (pair x y)))
    (b : V) (P : Finset V) (w : V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z ∈ P, 0 ≤ w z)
    (hm : Matching M) (hne : i ≠ j) (hd : Disjoint ({i,j} : Finset L) (legs M))
    (hp : Places M i j a y ξ) :
    (∑ ω, weight b P w M ω * block Φ (ξ ω) (legs (insert {i,j} M))) ≤
      ((2*M.card+1).factorial : ℝ) * chainPower G J P w M.card a y := by
  have he := hm.even.insert (insert_nonempty _ _) (pair_even hne) hd
  have hl : (legs (insert {i,j} M)).Nonempty := ⟨i,by rw [legs_insert]; simp⟩
  rw [← hm.initial_cost hne hd]
  refine one_block (weight_nonneg b P w M hw) (fun ω => h.rules (ξ ω))
    (chainPower_nonneg G J P w M.card a y hJ hw) he hl ?_
  intro H he' hs hc ht
  have c : Circuit M H i j := ⟨hm,⟨he',ht⟩,hne,hd,hs,hc⟩
  exact (circuit_mass h b P w c hp).le

end
end IsingCurrent.CJN.Links
