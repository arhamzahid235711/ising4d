import Ising4D.formal.GestProjection
import Ising4D.formal.ChargeHeld

/-!
# The averaged ordered-edge estimate at fixed interpolation parameter

The two orders have different side costs. Their upper bounds meet at
a common earlier *local* price, whose symmetry follows by exchanging
both terminal rows before any further deletion.
-/

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent Charges Depleted Finset Real Filter Thermal Narrow
open scoped Classical Topology

variable {S : Finset Site} {γ t C K : ℝ}

/-- Fixed positive error used for finite-volume approximations. -/
def toll (t : ℝ) : ℝ := 1 / (T t)^3

structure ValidCut (K t : ℝ) : Prop where
  scales : Physical K t
  volume : 1 ≤ radius 405 t
  pos : 0 < T t
  upper : upperError 2 Grid.criticalIR (wall t)
    (radius 395 t) (radius 385 t) (radius 330 t) ≤ toll t
  lower : lowerError 2 Grid.criticalIR K (wall t)
    (radius 405 t) (radius 400 t) (radius 395 t) ≤ toll t

theorem valid_cut : ∃ K, ∀ᶠ t in 𝓝[>] 0, ValidCut K t := by
  obtain ⟨K,hK,h⟩ := physical
  refine ⟨K,?_⟩
  filter_upwards [h,(radius_top (a := 405) (by norm_num)).eventually_ge_atTop 1,
    T_atTop.eventually_gt_atTop 0,physical_upper 3,physical_lower hK.le 3] with t hc hl ht hu hd
  refine ⟨hc,hl,ht,?_,?_⟩
  · simpa only [toll,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast] using hu
  · simpa only [toll,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast] using hd

theorem ValidCut.toll_pos (v : ValidCut K t) : 0 < toll t :=
  one_div_pos.mpr (pow_pos v.pos _)

theorem ValidCut.relative_pos (v : ValidCut K t) : 0 < relative t := by
  rw [relative_eq v.pos]
  exact rpow_pos_of_pos v.pos _

theorem inner_project (S : Finset Site) (r : ℕ) (P : Finset Site) :
    pullback S (inner r (S ∩ P)) = pullback S (inner r P) := by
  ext z
  simp [pullback,inner,mem_earlier,z.property]

theorem kept_project (S : Finset Site) (r R : ℕ) (P : Finset Site) :
    pullback S (kept r R (S ∩ P)) = pullback S (kept r R P) := by
  ext z
  simp [pullback,kept,inner,far,retain,mem_earlier,z.property]

theorem middle_project (S : Finset Site) (r R : ℕ) (P : Finset Site) :
    pullback S (middle r R (S ∩ P)) = pullback S (middle r R P) := by
  ext z
  simp [pullback,middle,mem_earlier,z.property]

theorem early_project (W : PalmWeights (Finset Site)) (γ : ℝ) (p : S) (u : ℝ)
    (a b : S) (d r : ℕ) :
    project W S (early γ p u a b d r) = W.avg (early γ p u a b d r) := by
  apply project_eq
  intro P
  simp only [early,strength,mask,inner_project]

theorem joint_project (W : PalmWeights (Finset Site)) (γ : ℝ) (p : S) (u : ℝ)
    (a b : S) (r R : ℕ) :
    project W S (joint γ p u a b r R) = W.avg (joint γ p u a b r R) := by
  apply project_eq
  intro P
  simp only [joint,strength,mask,kept_project,middle_project]

theorem cross_project (W : PalmWeights (Finset Site)) (γ : ℝ) (p : S) (u : ℝ)
    (a b : S) (l L r R : ℕ) :
    project W S (cross γ p u a b l L r R) = W.avg (cross γ p u a b l L r R) := by
  apply project_eq
  intro P
  simp only [cross,strength,mask,kept_project]

theorem early_flip (γ : ℝ) (p : S) (u : ℝ) (a b : S) (d r : ℕ) :
    early γ p u a b d r = early γ p u b a d r := by
  funext P
  exact Price.localJ_flip _ _ _ _ _ _ _ _

def before (t γ : ℝ) (p : S) (u : ℝ) (a b : S) (P : Finset Site) : ℝ :=
  oldTerm γ p (pullback S (kept (radius 385 t) (radius 330 t) P))
    (pullback S (middle (radius 385 t) (radius 330 t) P)) u a b

def during (t γ : ℝ) (p : S) (u : ℝ) (a b : S) (P : Finset Site) : ℝ :=
  let X := kept (radius 385 t) (radius 330 t) P
  Price.restricted (spinGraph S) (strength γ p u X) a b (mask γ a X) (mask γ b X)
    (spinRadius S) (radius 395 t) (wall t)

structure Priced (K C t γ : ℝ) (S : Finset Site) : Prop where
  valid : ValidCut K t
  nonneg : 0 ≤ γ
  sum : Summable (G γ)
  upper : γ ≤ betaC
  cost : 0 ≤ C
  paid : PricesAt C t γ nonneg sum S

theorem Priced.edge (g : Priced K C t γ S) (p : S) (hp : p.val = 0) (a b : S)
    (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1) (u : ℝ) (hu : u ∈ Set.Icc 0 γ) :
    let W := Cylinder.palmWeights g.nonneg g.sum 0
    |project W S (before t γ p u a b) - project W S (during t γ p u a b)| ≤
      3*(C*relative t) * project W S (early γ p u a b (radius 455 t) (radius 445 t)) +
        4*toll t := by
  intro W
  let r := radius 385 t
  let R := radius 330 t
  let j := joint γ p u a b r R
  let k := joint γ p u b a r R
  let m := cross γ p u a b (radius 405 t) (radius 300 t) r R
  let f := before t γ p u a b
  let q := during t γ p u a b
  let z := early γ p u a b (radius 455 t) (radius 445 t)
  have he (P : Finset Site) : f P ≤ q P + toll t ∧
      q P ≤ f P + (j P + k P) + m P + toll t := by
    have h := Scales.gest g.valid.scales g.nonneg g.sum g.upper
      (strength_nonneg g.nonneg hu.1 p (kept r R P)) (strength_le g.nonneg hu.2 p _)
      (mask_rule g.nonneg g.sum a (kept r R P)) (mask_rule g.nonneg g.sum b (kept r R P))
      ((maxRadius_le_l1 _).trans (ha.trans g.valid.volume))
      ((maxRadius_le_l1 _).trans (hb.trans g.valid.volume))
      _ (middle_subset S r R P)
    exact ⟨h.1.trans (add_le_add le_rfl g.valid.upper),h.2.trans (add_le_add le_rfl g.valid.lower)⟩
  have h₁ := project_mono W S (f := f) (g := fun P => q P + toll t) (fun P => (he P).1)
  have h₂ := project_mono W S (f := q) (g := fun P => f P + (j P + k P) + m P + toll t)
    (fun P => (he P).2)
  rw [project_add,project_const] at h₁
  rw [project_add,project_add,project_add,project_add,project_const] at h₂
  have hj : project W S j ≤ C*relative t * project W S z + toll t := by
    rw [joint_project,early_project]
    exact (g.paid p hp a b ha hb u hu).1
  have hk : project W S k ≤ C*relative t * project W S z + toll t := by
    rw [joint_project,early_project,early_flip]
    exact (g.paid p hp b a hb ha u hu).1
  have hm : project W S m ≤ C*relative t * project W S z + toll t := by
    rw [cross_project,early_project]
    exact (g.paid p hp a b ha hb u hu).2
  have hz : 0 ≤ project W S z := by
    rw [← project_const W S 0]
    exact project_mono W S (fun P => Price.localJ_nonneg _ _ _ _ _ _ _ _
      (strength_nonneg g.nonneg hu.1 p _) (mask_rule g.nonneg g.sum a _).nonneg
      (mask_rule g.nonneg g.sum b _).nonneg)
  have hn := mul_nonneg (mul_nonneg g.cost g.valid.relative_pos.le) hz
  change |project W S f - project W S q| ≤ 3*(C*relative t) * project W S z + 4*toll t
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hj,hk,hm,hn,g.valid.toll_pos]

end
end IsingLattice.Gest
