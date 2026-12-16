import Ising4D.formal.PriceLeg
import Ising4D.formal.HitLocal

/-!
# Separating a retained exterior flag from a local price

A one-sided product comparison for each of the two marked currents
suffices. The exterior expectation retains the original finite mass.
In particular we never need a lower bound for a finite partition row.
-/

namespace IsingCurrent.HitProduct

open Finset CurrentSwitch ConnectedHit Simultaneous Ordered HitSquare HitDetector Detector Price
open scoped Classical
noncomputable section

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable {G : Bonds E V} {J : E → ℝ} {a c v : V} {u h k : V → ℝ}
variable {I O : E → Prop} {ε p q : ℝ}

/-- Subprobability terminal row with nonnegative weights. -/
structure Row (G : Bonds E V) (J : E → ℝ) (v : V) (h : V → ℝ) : Prop where
  bonds : ∀ e, 0 ≤ J e
  nonneg : ∀ x, 0 ≤ h x
  mass : amount G J h v ∅ ≤ 1

theorem Row.unit (r : Row G J v h) {F : Counts E → ℝ}
    (hf : ∀ n, 0 ≤ F n ∧ F n ≤ 1) :
    0 ≤ test G J v h F ∧ test G J v h F ≤ 1 :=
  test_unit _ _ _ _ r.bonds r.nonneg r.mass hf

theorem Row.upper (r : Row G J v h) {F H : Counts E → ℝ} (hε : 0 ≤ ε)
    (hf : ∀ n, 0 ≤ F n ∧ F n ≤ 1) (hg : ∀ n, 0 ≤ H n ∧ H n ≤ 1)
    (he : ∀ n, F n ≤ H n + ε) :
    test G J v h F ≤ test G J v h H + ε := by
  simpa only [one_mul] using test_upper G J v h r.bonds r.nonneg r.mass zero_le_one hε
    (fun n => (abs_of_nonneg (hf n).1).trans_le (hf n).2)
    (fun n => (abs_of_nonneg (hg n).1).trans_le (hg n).2)
    (fun n => (he n).trans_eq (one_mul _).symm)

/-- Indicator or fractional test on the sum of two independent counts. -/
def coupled (G : Bonds E V) (J : E → ℝ) (v : V) (h k : V → ℝ) (F : Counts E → ℝ) :=
  test G J v h (fun n => test G J v k (fun m => F (n+m)))

theorem coupled_unit (rh : Row G J v h) (rk : Row G J v k)
    {F : Counts E → ℝ} (hf : ∀ n, 0 ≤ F n ∧ F n ≤ 1) :
    0 ≤ coupled G J v h k F ∧ coupled G J v h k F ≤ 1 :=
  rh.unit fun n => rk.unit fun m => hf (n+m)

theorem coupled_upper (rh : Row G J v h) (rk : Row G J v k)
    {F H : Counts E → ℝ} (hε : 0 ≤ ε)
    (hf : ∀ n, 0 ≤ F n ∧ F n ≤ 1) (hg : ∀ n, 0 ≤ H n ∧ H n ≤ 1)
    (he : ∀ n, F n ≤ H n + ε) :
    coupled G J v h k F ≤ coupled G J v h k H + ε :=
  rh.upper hε (fun n => rk.unit fun m => hf (n+m)) (fun n => rk.unit fun m => hg (n+m))
    (fun n => rk.upper hε (fun m => hf (n+m)) (fun m => hg (n+m)) (fun m => he (n+m)))

theorem coupled_scale (G : Bonds E V) (J : E → ℝ) (v : V) (h k : V → ℝ)
    (t : ℝ) (F : Counts E → ℝ) :
    coupled G J v h k (fun n => t * F n) = t * coupled G J v h k F := by
  simp only [coupled,test_scale]

private theorem prod_unit {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ x*y ∧ x*y ≤ 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

theorem coupled_gap (ru : Row G J v u) (rh : Row G J v h) (rk : Row G J v k)
    (gh : ProductGap G J J J v v h u h I O ε)
    (gk : ProductGap G J J J v v k u k I O ε) (hε : 0 ≤ ε)
    (F D : Counts E → ℝ) (hf : ∀ n, 0 ≤ F n ∧ F n ≤ 1)
    (hd : ∀ n, 0 ≤ D n ∧ D n ≤ 1) (hi : Observes I F) (ho : Observes O D) :
    coupled G J v h k (fun n => F n * D n) ≤
      coupled G J v u u F * coupled G J v h k D + 2*ε := by
  let A (n l : Counts E) := test G J v k (fun m => F (n+m) * D (l+m))
  let B (n l : Counts E) :=
    test G J v u (fun m => F (n+m)) * test G J v k (fun m => D (l+m))
  have hA (n l) : 0 ≤ A n l ∧ A n l ≤ 1 :=
    rk.unit fun m => prod_unit (hf (n+m)) (hd (l+m))
  have hB (n l) : 0 ≤ B n l ∧ B n l ≤ 1 :=
    prod_unit (ru.unit fun m => hf (n+m)) (rk.unit fun m => hd (l+m))
  have h₁ : PairObserves I O A := by
    intro n l n' l' hn hl
    unfold A
    apply congrArg (test G J v k)
    funext m
    rw [hi (n+m) (n'+m) (fun e he => by simp [hn e he]),
        ho (l+m) (l'+m) (fun e he => by simp [hl e he])]
  have h₂ (n l : Counts E) : A n l ≤ B n l + ε := by
    have hg := gk zero_le_one (fun m r => F (n+m) * D (l+r)) (by
      intro m r m' r' hm hr
      dsimp only
      rw [hi (n+m) (n+m') (fun e he => by simp [hm e he]),
          ho (l+r) (l+r') (fun e he => by simp [hr e he])])
      (fun m r => prod_unit (hf (n+m)) (hd (l+r)))
    simp only [test_scale,one_mul] at hg
    unfold A B
    refine hg.trans_eq ?_
    have hswap (m : Counts E) :
        F (n+m) * test G J v k (fun r => D (l+r)) =
        test G J v k (fun r => D (l+r)) * F (n+m) := mul_comm _ _
    simp_rw [hswap,test_scale]
    rw [mul_comm]
  have h₃ := gh zero_le_one A h₁ hA
  rw [one_mul] at h₃
  have h₄ := ru.upper hε (fun n => rh.unit (hA n)) (fun n => rh.unit (hB n))
    (fun n => rh.upper hε (hA n) (hB n) (h₂ n))
  refine h₃.trans ((add_le_add h₄ le_rfl).trans_eq ?_)
  simp only [B,test_scale]
  let Z := coupled G J v h k D
  change test G J v u (fun n => test G J v u (fun m => F (n+m)) * Z) + ε + ε =
    coupled G J v u u F * Z + 2*ε
  simp_rw [mul_comm _ Z,test_scale]
  unfold coupled
  ring

/-- Changing just one endpoint suffices for a purely local pair. -/
theorem coupled_inner (ru : Row G J v u) (rh : Row G J v h)
    (gh : ProductGap G J J J v v h u h I O ε)
    (F : Counts E → ℝ) (hf : ∀ n, 0 ≤ F n ∧ F n ≤ 1) (hi : Observes I F) :
    coupled G J v h u F ≤ coupled G J v u u F + ε := by
  have h₁ : Observes I (fun n => test G J v u (fun m => F (n+m))) := by
    intro n n' hn
    apply congrArg (test G J v u)
    funext m
    exact hi (n+m) (n'+m) (fun e he => by simp [hn e he])
  simpa only [coupled,one_mul] using gh.inner ru.bonds ru.nonneg rh.mass zero_le_one _
    h₁ (fun n => ru.unit (fun m => hf (n+m)))

/-- Reinsert the full-volume point weight, never dividing by a finite row. -/
theorem law_coupled (G : Bonds E V) (J : E → ℝ) (v c : V) (u : V → ℝ)
    (I : E → Prop) (D : Counts E → Prop) (hJ : ∀ e, 0 ≤ J e) (hp : 0 < p)
    (F : HitLocal.View V → ℝ) :
    (∑ s, HitLocal.law G J u c v I D s * F s) =
      p * coupled G J v (pin c p) u (fun N => F (HitLocal.read G v I D N)) := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun s => |F s|)).bddAbove
  rw [HitLocal.law_stat,coupled,test_pin,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  exact (test_order G J v u J (pair v c)
    (fun n m => F (HitLocal.read G v I D (n+m))) hJ
      (fun _ _ => show _ ≤ B from hB (Set.mem_range_self _))).symm

end
end IsingCurrent.HitProduct
