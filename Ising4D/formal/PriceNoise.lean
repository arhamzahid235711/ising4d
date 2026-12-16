import Ising4D.formal.PriceRoots

/-!
# Absolute costs of contacts with the sampled depletion

A mark whose neighbourhood meets the old Palm set can be removed before
its two-source switch. This removal uses a union bound under the original
Palm law, with both spin factors retained at the mark. No independence
between the local price and this exception is required.
-/

namespace IsingLattice.Narrow
noncomputable section

open IsingCurrent Price Charges Finset Filter
open scoped Classical

variable {γ I : ℝ} {S : Finset Site} {D N : ℕ}

/-- A hole visible in a finite neighbourhood of the mark. -/
def nearHole (S : Finset Site) (v : S) (N : ℕ) (P : Finset Site) : Prop :=
  ∃ x : S, x.val ∈ P ∧ radiusAt S v.val x ≤ N

def holeTest (S : Finset Site) (v : S) (N : ℕ) (P : Finset Site) : ℝ :=
  if nearHole S v N P then 1 else 0

def noise (I : ℝ) (N D : ℕ) : ℝ :=
  (2*(N:ℝ)+1)^4 * (2 * (I / (1+(D:ℝ))^2))

theorem member_avg (hγ : 0 ≤ γ) (hs : Summable (G γ)) (x : Site) :
    (Cylinder.palmWeights hγ hs 0).avg (member x) ≤ 2*G γ x := by
  have he : (Cylinder.palmWeights hγ hs 0).avg (member x) = visit γ x := by
    simp only [PalmWeights.avg,visit,palmJoint,member,and_self]
    rfl
  rw [he]
  exact (visit_bounds hγ hs x).2

theorem holeTest_unit (v : S) (N : ℕ) (P : Finset Site) : |holeTest S v N P| ≤ 1 := by
  unfold holeTest
  split <;> simp

theorem hole_avg (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hI : 0 ≤ I)
    (hIR : InfraredMajorant γ I) (v : S) (hv : D+N ≤ spinRadius S v) :
    (Cylinder.palmWeights hγ hs 0).avg (holeTest S v N) ≤ noise I N D := by
  let W := Cylinder.palmWeights hγ hs 0
  let A := (hitRegion S v.val N).toFinset
  have hk : A.card ≤ (2*N+1)^4 :=
    card_in_box A v.val N (fun x hx => (show x ∈ hitRegion S v.val N from Set.mem_toFinset.mp hx))
  have hb (P : Finset Site) : |∑ x ∈ A, member x.val P| ≤ (A.card:ℝ) := by
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ =>
      member_abs x.val P).trans_eq (by simp))
  have hm : W.avg (holeTest S v N) ≤ W.avg (fun P => ∑ x ∈ A, member x.val P) := by
    refine W.avg_le (holeTest_unit _ _ ) hb fun P => ?_
    unfold holeTest
    split
    · rename_i h
      obtain ⟨x,hx,hr⟩ := h
      have he : x ∈ A := Set.mem_toFinset.mpr hr
      simpa only [member,if_pos hx] using
        single_le_sum (f:=fun y:S => member y.val P) (fun _ _ => (member_bounds _ _).1) he
    · exact sum_nonneg fun _ _ => (member_bounds _ _).1
  apply hm.trans
  rw [sum_avg W A (fun x P => member x.val P) (fun _ _ => member_abs _ _)]
  calc
    _ ≤ ∑ _ ∈ A, 2 * (I / (1+(D:ℝ))^2) := by
      refine sum_le_sum fun x hx => (member_avg hγ hs x.val).trans
        (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      have hr : maxRadius (x.val-v.val) ≤ N := (show x ∈ hitRegion S v.val N from Set.mem_toFinset.mp hx)
      have ht := maxRadius_add_le (v.val-x.val) x.val
      rw [sub_add_cancel,maxRadius_symm] at ht
      unfold spinRadius at hv
      have hd : (D:ℝ) ≤ maxRadius x.val := by exact_mod_cast (show D ≤ maxRadius x.val by omega)
      apply (le_div_iff₀ (by positivity)).mpr
      exact (mul_le_mul_of_nonneg_left (by gcongr : (1+(D:ℝ))^2 ≤
        (1+(maxRadius x.val:ℝ))^2) (G_nonneg hγ _)).trans (hIR _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,noise]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hk

def holeScore (S : Finset Site) (γ : ℝ) (N : ℕ) (V : Set S) (P : Finset Site) : ℝ :=
  ∑ v ∈ V.toFinset, (G γ v.val)^2 * holeTest S v N P

def visitScore (S : Finset Site) (γ : ℝ) (V : Set S) (P : Finset Site) : ℝ :=
  ∑ v ∈ V.toFinset, G γ v.val * member v.val P

theorem hole_unit (γ : ℝ) (N : ℕ) (V : Set S) (P : Finset Site) :
    |holeScore S γ N V P| ≤ spinSum S γ V := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (holeTest_unit _ _ _)

theorem visit_unit (hγ : 0 ≤ γ) (hs : Summable (G γ)) (V : Set S) (P : Finset Site) :
    |visitScore S γ V P| ≤ chi γ := by
  have he : visitScore S γ V P = visits γ 0 (V.toFinset.map (negMark S)) P := by
    simp only [visitScore,visits,sum_map,negMark,Function.Embedding.coeFn_mk,
      neg_neg,sub_zero,G_neg hγ]
  rw [he]
  exact visits_abs hγ hs _ _ _

theorem hole_score_avg (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hI : 0 ≤ I)
    (hIR : InfraredMajorant γ I) {V : Set S} (hv : ∀ v ∈ V, D+N ≤ spinRadius S v) :
    (Cylinder.palmWeights hγ hs 0).avg (holeScore S γ N V) ≤ spinSum S γ V * noise I N D := by
  have hb (v : S) (P) : |G γ v.val ^ 2 * holeTest S v N P| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (holeTest_unit _ _ _)).trans
      (pow_le_one₀ (G_nonneg hγ _) (G_le_one hγ _))
  unfold holeScore spinSum
  rw [sum_avg _ _ _ hb,sum_mul]
  refine sum_le_sum fun v hv' => ?_
  rw [PalmWeights.avg_mul]
  exact mul_le_mul_of_nonneg_left
    (hole_avg hγ hs hI hIR _ (hv _ (Set.mem_toFinset.mp hv'))) (sq_nonneg _)

theorem visit_score_avg (hγ : 0 ≤ γ) (hs : Summable (G γ)) (V : Set S) :
    (Cylinder.palmWeights hγ hs 0).avg (visitScore S γ V) ≤ 2 * spinSum S γ V := by
  have hb (v : S) (P) : |G γ v.val * member v.val P| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (G_nonneg hγ _)]
    exact (mul_le_of_le_one_right (G_nonneg hγ _) (member_abs _ _)).trans (G_le_one hγ _)
  unfold visitScore spinSum
  rw [sum_avg _ _ _ hb,mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [PalmWeights.avg_mul,sq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (member_avg hγ hs _) (G_nonneg hγ _)

end
end IsingLattice.Narrow
