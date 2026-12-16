import Ising4D.formal.CJNChainCount

/-!
# Reducing coefficient products to connected pairings

The finite index ω can include all marker locations as well as an
endpoint. Resolve the factors simultaneously for all ω, so a bound
on each weighted terminal chain suffices. In particular there is no
extra permutation factor when the marker locations are summed.
-/

namespace IsingCurrent.CJN.Links

open Finset
open scoped Classical
noncomputable section

variable {L Ω : Type*} [DecidableEq L] [Fintype Ω]

structure Rules (f : Finset L → ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ f A
  parity : ∀ A, ¬Even A.card → f A = 0
  split : ∀ (i j : L) (C : Finset L), i ≠ j → i ∉ C → j ∉ C → C.Nonempty →
    f (insert i (insert j C)) ≤ ∑ S ∈ C.powerset, f (insert i S) * f (insert j (C \ S))

def mass (w : Ω → ℝ) (f : Ω → Finset L → ℝ) (F : Family L) : ℝ :=
  ∑ ω, w ω * ∏ A ∈ F, f ω A

variable {E F : Family L} {A C S : Finset L} {i j : L}
variable {w : Ω → ℝ} {f : Ω → Finset L → ℝ} {B : ℝ}

theorem mass_odd (hr : ∀ ω, Rules (f ω)) (ha : A ∈ F) (ho : ¬Even A.card) :
    mass w f F = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  rw [prod_eq_zero ha ((hr ω).parity A ho),mul_zero]

theorem mass_split (hw : ∀ ω, 0 ≤ w ω) (hr : ∀ ω, Rules (f ω))
    (hf : EvenFamily F) (ha : A ∈ F) (he : insert i (insert j C) = A)
    (hi : i ∉ C) (hj : j ∉ C) (hne : i ≠ j) (hC : C.Nonempty) :
    mass w f F ≤ ∑ S ∈ C.powerset, mass w f (child F A i j C S) := by
  unfold mass
  rw [sum_comm (s := C.powerset)]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hw ω)
  have hu : f ω A ≤ ∑ S ∈ C.powerset, f ω (insert i S) * f ω (insert j (C \ S)) := by
    rw [← he]
    exact (hr ω).split i j C hne hi hj hC
  rw [← mul_prod_erase F (f ω) ha]
  refine (mul_le_mul_of_nonneg_right hu
    (prod_nonneg (s := F.erase A) fun D _ => (hr ω).nonneg D)).trans_eq ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun S hs =>
    (allocation_product hf ha he hi hj hne (mem_powerset.mp hs) (f ω)).symm

theorem child_bound (hr : ∀ ω, Rules (f ω)) (hB : 0 ≤ B)
    (hf : EvenFamily F) (hl : legs E = legs F) (hc : Connected E F)
    (ha : A ∈ F) (he : insert i (insert j C) = A)
    (hi : i ∉ C) (hj : j ∉ C) (hne : i ≠ j) (ht : Tied E (F.erase A) i j)
    (ih : ∀ H, EvenFamily H → legs E = legs H → Connected E H → H.card = F.card + 1 →
      mass w f H ≤ budget H * B) (hs : S ⊆ C) :
    mass w f (child F A i j C S) ≤ budget (child F A i j C S) * B := by
  have hu := (allocation_union (i := i) (j := j) hs).trans he
  have hd := allocation_disjoint hi hj hne hs
  have hb := mul_nonneg (budget_nonneg (child F A i j C S)) hB
  by_cases h₁ : Even (insert i S).card
  · by_cases h₂ : Even (insert j (C \ S)).card
    · exact ih _ (split_family hf ha hu hd (insert_nonempty _ _) h₁ (insert_nonempty _ _) h₂)
        (hl.trans (split_legs ha hu).symm)
        (hc.split ha ht (mem_insert_self _ _) (mem_insert_self _ _) hu)
        (split_card hf ha hu hd (insert_nonempty _ _) (insert_nonempty _ _))
    · exact (mass_odd hr (mem_insert_of_mem (mem_insert_self _ _)) h₂).trans_le hb
  · exact (mass_odd hr (mem_insert_self _ _) h₁).trans_le hb

theorem nonpair_split (he : EvenFamily E) (hf : EvenFamily F) (hl : legs E = legs F)
    (ha : A ∈ F) (hne : A.card ≠ 2) :
    ∃ i j C, insert i (insert j C) = A ∧ i ∉ C ∧ j ∉ C ∧ i ≠ j ∧
      Tied E (F.erase A) i j ∧ C.Nonempty := by
  obtain ⟨hA,heA⟩ := hf.blocks A ha
  obtain ⟨i,hi⟩ := hA
  obtain ⟨j,hj,hij,ht⟩ := exterior_mate he hf hl ha hi
  have hj' := mem_erase.mpr ⟨hij.symm,hj⟩
  let C := (A.erase i).erase j
  have hc : insert i (insert j C) = A := by
    rw [show C = (A.erase i).erase j from rfl,insert_erase hj',insert_erase hi]
  have hi' : i ∉ C := fun h => not_mem_erase i A (mem_erase.mp h).2
  have hj'' : j ∉ C := not_mem_erase _ _
  refine ⟨i,j,C,hc,hi',hj'',hij,ht,card_pos.mp ?_⟩
  have hk : A.card = C.card + 1 + 1 := by
    rw [← hc,card_insert_of_not_mem (by simp [hij,hi']),card_insert_of_not_mem hj'']
  omega

/-- It suffices to control each connected final pairing separately. -/
theorem resolve (hw : ∀ ω, 0 ≤ w ω) (hr : ∀ ω, Rules (f ω)) (hB : 0 ≤ B)
    (he : EvenFamily E)
    (ht : ∀ H, EvenFamily H → legs E = legs H → Connected E H →
      (∀ A ∈ H, A.card = 2) → mass w f H ≤ B)
    (hf : EvenFamily F) (hl : legs E = legs F) (hc : Connected E F) :
    mass w f F ≤ budget F * B := by
  generalize hn : (legs E).card - F.card = n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases hp : ∀ A ∈ F, A.card = 2
    · rw [budget_pairs hp,one_mul]
      exact ht F hf hl hc hp
    push_neg at hp
    obtain ⟨A,ha,hA⟩ := hp
    obtain ⟨i,j,C,hu,hi,hj,hij,hc',hC⟩ := nonpair_split he hf hl ha hA
    refine (mass_split hw hr hf ha hu hi hj hij hC).trans ?_
    rw [← budget_sum hf ha hu hi hj hij,Finset.sum_mul]
    refine sum_le_sum fun S hs => child_bound hr hB hf hl hc ha hu hi hj hij hc'
      (fun H hH hL hK hcard => ?_) (mem_powerset.mp hs)
    have hlt := hH.card_le
    rw [← hL] at hlt
    exact ih ((legs E).card - H.card) (by omega) hH hL hK rfl

theorem one_block (hw : ∀ ω, 0 ≤ w ω) (hr : ∀ ω, Rules (f ω)) (hB : 0 ≤ B)
    (he : EvenFamily E) (hne : (legs E).Nonempty)
    (ht : ∀ H, EvenFamily H → legs E = legs H → Connected E H →
      (∀ A ∈ H, A.card = 2) → mass w f H ≤ B) :
    (∑ ω, w ω * f ω (legs E)) ≤ cost (legs E) * B := by
  have hev : Even (legs E).card := by
    simpa using he.filtered (p := fun _ => True) (fun _ _ _ _ _ _ => Iff.rfl)
  have hc : Connected E {legs E} := fun p _ hs => hs _ (mem_singleton_self _)
  simpa only [mass,budget,prod_singleton] using resolve hw hr hB he ht (even_singleton hne hev)
    (legs_singleton _).symm hc

end
end IsingCurrent.CJN.Links
