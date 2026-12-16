import Ising4D.formal.FreeDisconnection

/-!
# Summing occupied bond positions without doubling their contribution
-/

namespace IsingLattice
noncomputable section
open Finset

/-- An identity for an arbitrary ordered test, with no symmetry of the test. -/
theorem sum_bonds (S : Finset Site) (f : Site → Site → ℝ) :
    ∑ e : bonds S, f e.val.1 e.val.2 =
      ∑ a ∈ S, ∑ i : Fin 4, if a + step i ∈ S then f a (a + step i) else 0 := by
  let U := (S ×ˢ (univ : Finset (Fin 4))).filter fun p => p.1 + step p.2 ∈ S
  have he (p : Site × Fin 4) (hp : p ∈ U) : (p.1,p.1 + step p.2) ∈ bonds S := by
    obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
    exact mem_bonds.mpr ⟨⟨(mem_product.mp hp₁).1,hp₂⟩,p.2,rfl⟩
  have hu : (∑ a ∈ S, ∑ i : Fin 4, if a + step i ∈ S then f a (a + step i) else 0) =
      ∑ p ∈ U, f p.1 (p.1 + step p.2) := by
    rw [show U = _ from rfl, sum_filter, sum_product]
  rw [hu]
  symm
  apply sum_bij (fun p hp => (⟨_,he p hp⟩ : bonds S)) (fun _ _ => mem_univ _)
  · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb hij
    have h : (a,a+step i) = (b,b+step j) := congrArg (fun e : bonds S => e.val) hij
    have hx : a = b := congrArg Prod.fst h
    subst b
    have hy : step i = step j := add_left_cancel (congrArg Prod.snd h : a+step i = a+step j)
    rw [step_injective hy]
  · rintro ⟨⟨a,b⟩,hab⟩ _
    obtain ⟨⟨ha,hb⟩,i,hi⟩ := mem_bonds.mp hab
    change b = a + step i at hi
    subst b
    refine ⟨(a,i),mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_univ _⟩,hb⟩,rfl⟩
  · exact fun _ _ => rfl

theorem bond_sum_le (S : Finset Site) (u : Site → ℝ) (hn : ∀ x, 0 ≤ u x) :
    (∑ e : bonds S, u e.val.1) ≤ 4 * ∑ x ∈ S, u x := by
  rw [sum_bonds S (fun x _ => u x), Finset.mul_sum]
  apply sum_le_sum
  intro a _
  calc
    _ ≤ ∑ _i : Fin 4, u a := sum_le_sum fun i _ => by split <;> simp [hn]
    _ = _ := by simp

theorem bond_G_sum_le (S : Finset Site) {γ : ℝ} (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (x : Site) :
    (∑ e : bonds S, G γ (x - e.val.1)) ≤ 4 * chi γ := by
  apply (bond_sum_le S (fun v => G γ (x-v)) (fun _ => G_nonneg hγ _)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hinv : (fun v => G γ (x-v)) = (fun v => G γ (v-x)) := by
    funext v
    rw [← neg_sub v x, G_neg hγ]
  rw [hinv, ← G_row_tsum γ x]
  exact (G_row_summable hs x).sum_le_tsum _ (fun _ _ => G_nonneg hγ _)

end
end IsingLattice
