import Ising4D.formal.SimonLieb
import Ising4D.formal.SpinContinuity

/-!
# Exponential summability and openness from the finite-box exit bound

For a finite set A of test sites, take the supremum over translations z
of the weighted row sum on A, tilted by exp(−p |z|₁). It is finite before
any decay estimate. Translation by an exit step costs at most exp(pR)
where R bounds the length of a step from the original root to the far
endpoint. If the finite exit mass times that factor is less than one,
the supremum is bounded independently of A.
-/

namespace IsingLattice
noncomputable section
open Finset Filter IsingCurrent
open scoped Topology

theorem l1_add_le (x y : Site) : l1 (x+y) ≤ l1 x + l1 y := by
  unfold l1
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => Int.natAbs_add_le _ _

def expWeight (p : ℝ) (x : Site) := Real.exp (p * (l1 x : ℝ))

namespace Simon
variable {β p : ℝ} {r : ℕ}

def exitSpan (r : ℕ) : ℕ := 4*(r+1)+1

def exitMass (β : ℝ) (r : ℕ) : ℝ := 8 * ∑ u ∈ shell r, charge β r u

def cost (β : ℝ) (r : ℕ) (p : ℝ) : ℝ :=
  exitMass β r * Real.exp (p * (exitSpan r : ℝ))

def tilt (p : ℝ) (x z : Site) : ℝ := Real.exp (p * ((l1 x : ℝ) - (l1 z : ℝ)))

def row (A : Finset Site) (β p : ℝ) (z : Site) : ℝ :=
  ∑ x ∈ A, tilt p x z * G β (x-z)

def cap (A : Finset Site) (β p : ℝ) : ℝ := ⨆ z, row A β p z

def inner (r : ℕ) (p : ℝ) : ℝ := ∑ y ∈ box (r+1), expWeight p y

theorem tilt_pos (p : ℝ) (x z : Site) : 0 < tilt p x z := Real.exp_pos _

theorem tilt_le (hp : 0 ≤ p) (x z : Site) : tilt p x z ≤ expWeight p (x-z) := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hp
  apply sub_le_iff_le_add.mpr
  have h := l1_add_le (x-z) z
  rw [sub_add_cancel] at h
  exact_mod_cast h

theorem tilt_move (hp : 0 ≤ p) (x z v : Site) (hv : l1 v ≤ exitSpan r) :
    tilt p x z ≤ Real.exp (p * (exitSpan r : ℝ)) * tilt p x (z+v) := by
  unfold tilt
  rw [← Real.exp_add, ← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hp
  have h : (l1 (z+v) : ℝ) ≤ l1 z + (exitSpan r : ℝ) := by
    exact_mod_cast (l1_add_le z v).trans (Nat.add_le_add_left hv (l1 z))
  linarith only [h]

theorem row_le_cap (hβ : 0 ≤ β) (hp : 0 ≤ p) (A : Finset Site) (z : Site) :
    row A β p z ≤ cap A β p := by
  apply le_ciSup
  refine ⟨∑ x ∈ A, expWeight p x, ?_⟩
  rintro _ ⟨w,rfl⟩
  apply sum_le_sum
  intro x _
  refine (mul_le_of_le_one_right (tilt_pos p x w).le (G_le_one hβ _)).trans ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hp)

theorem moved_row (hβ : 0 ≤ β) (hp : 0 ≤ p) (A : Finset Site) (z v : Site)
    (hv : l1 v ≤ exitSpan r) :
    (∑ x ∈ A, tilt p x z * G β (x-z-v)) ≤
      Real.exp (p * (exitSpan r : ℝ)) * cap A β p := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (row_le_cap hβ hp A (z+v)) (Real.exp_pos _).le)
  rw [row, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sub_sub, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tilt_move hp _ _ _ hv) (G_nonneg hβ _)

theorem inner_le (hp : 0 ≤ p) (A : Finset Site) (z : Site) (r : ℕ) :
    (∑ x ∈ A, tilt p x z * (if x-z ∈ box (r+1) then 1 else 0)) ≤ inner r p := by
  let f := fun y => if y ∈ box (r+1) then expWeight p y else 0
  have hn (y : Site) : 0 ≤ f y := by
    unfold f
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have h := sum_shift_le A (box (r+1)) (-z) f hn (fun y hy => if_neg hy)
  refine le_trans ?_ (h.trans ?_)
  · apply sum_le_sum
    intro x _
    simp only [f, ← sub_eq_add_neg]
    split
    · rw [mul_one]
      exact tilt_le hp _ _
    · simp
  · exact sum_le_sum fun y hy => by simp [f,hy]


theorem kernel_le (hβ : 0 ≤ β) (hp : 0 ≤ p) (A : Finset Site) (z : Site) (r : ℕ) :
    (∑ x ∈ A, tilt p x z * kernel β r (x-z)) ≤ cost β r p * cap A β p := by
  let M := Real.exp (p * (exitSpan r : ℝ)) * cap A β p
  calc
    _ ≤ ∑ _i : Fin 4, ∑ u ∈ shell r, charge β r u * (M+M) := by
      simp only [kernel, mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      apply sum_le_sum
      intro u hu
      have hl := l1_le_of_mem_box (mem_sdiff.mp hu).1
      have hspan (v : Site) (hv : l1 v = 1) : l1 (u+v) ≤ exitSpan r :=
        (l1_add_le u v).trans (Nat.add_le_add hl hv.le)
      have hpos := moved_row hβ hp A z (u+step i) (hspan _ (l1_step i))
      have hneg := moved_row hβ hp A z (u-step i) (by
        rw [sub_eq_add_neg]
        exact hspan _ (by simp))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (add_le_add hpos hneg) (charge_nonneg hβ r u))
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun x _ => by ring_nf; exact le_rfl
    _ = _ := by
      simp [M, cost, exitMass, ← sum_mul]
      ring

theorem cap_le (hβ : 0 ≤ β) (hp : 0 ≤ p) (A : Finset Site) (hc : cost β r p < 1) :
    cap A β p ≤ inner r p / (1 - cost β r p) := by
  have h : cap A β p ≤ inner r p + cost β r p * cap A β p := by
    apply ciSup_le
    intro z
    refine le_trans ?_ (add_le_add (inner_le hp A z r) (kernel_le hβ hp A z r))
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (simon_lieb hβ r _) (tilt_pos _ _ _).le
  exact (le_div_iff₀ (sub_pos.mpr hc)).mpr (by linarith only [h])

/-- A finite check implies summability of the exponentially tilted
infinite-volume row. The case p = 0 gives ordinary summability. -/
theorem summable_of_cost (hβ : 0 ≤ β) (hp : 0 ≤ p) (hc : cost β r p < 1) :
    Summable (fun x => expWeight p x * G β x) := by
  apply summable_of_sum_le (c := inner r p / (1-cost β r p))
    (fun _ => mul_nonneg (Real.exp_pos _).le (G_nonneg hβ _))
  intro A
  have h := (row_le_cap hβ hp A 0).trans (cap_le hβ hp A hc)
  simpa [row, tilt, expWeight, l1] using h

theorem summable_of_mass (hβ : 0 ≤ β) (hc : exitMass β r < 1) :
    Summable (G β) := by
  have hc' : cost β r 0 < 1 := by simpa [cost] using hc
  simpa [expWeight] using summable_of_cost hβ le_rfl hc'


theorem exists_mass_lt_one (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ∃ r, exitMass β r < 1 := by
  have hb : Tendsto (fun r => ∑ x ∈ box r, G β x) atTop (𝓝 (chi β)) :=
    hs.hasSum.comp tendsto_box
  have hd := (hb.comp (tendsto_add_atTop_nat 1)).sub hb
  have ht : Tendsto (fun r => 8 * (Real.tanh β *
      ((∑ x ∈ box (r+1), G β x) - (∑ x ∈ box r, G β x)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, mul_zero] using
      (hd.const_mul (Real.tanh β)).const_mul 8
  obtain ⟨r,hr⟩ := (ht.eventually_lt_const zero_lt_one).exists
  refine ⟨r,lt_of_le_of_lt ?_ hr⟩
  have hdiff : (∑ x ∈ box (r+1), G β x) - (∑ x ∈ box r, G β x) =
      ∑ x ∈ shell r, G β x := by
    exact (eq_sub_of_add_eq (sum_sdiff (f := G β) (box_mono (Nat.le_succ r)))).symm
  rw [hdiff, mul_sum (s := shell r) (a := Real.tanh β)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => charge_le hβ r u) (by norm_num)

theorem tanh_continuousAt (β : ℝ) : ContinuousAt Real.tanh β := by
  have hs : ContinuousAt Real.sinh β := by
    rw [show Real.sinh = _ from funext Real.sinh_eq]
    exact (continuousAt_id.rexp.sub continuousAt_id.neg.rexp).div_const _
  have hc : ContinuousAt Real.cosh β := by
    rw [show Real.cosh = _ from funext Real.cosh_eq]
    exact (continuousAt_id.rexp.add continuousAt_id.neg.rexp).div_const _
  rw [show Real.tanh = _ from funext Real.tanh_eq_sinh_div_cosh]
  exact hs.div hc (Real.cosh_pos _).ne'

theorem exitMass_continuousAt (r : ℕ) (β : ℝ) :
    ContinuousAt (fun t => exitMass t r) β := by
  have h (u : Site) (hu : u ∈ shell r) :
      ContinuousAt (fun t => charge t r u) β := by
    have hp : ({0,u} : Finset Site) ⊆ box (r+1) := by
      simp [insert_subset_iff, origin_mem, (mem_sdiff.mp hu).1]
    simp only [charge, if_pos hu]
    exact (tanh_continuousAt β).mul
      (finiteCorr_hasDerivAt (supported_pair 0 u) hp β).continuousAt
  exact (tendsto_finset_sum (f := fun u t => charge t r u) (a := charge β r)
    (shell r) (fun u hu => (h u hu).tendsto)).const_mul 8

theorem exists_above {a : ℝ} {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 a, P x) :
    ∃ x, a < x ∧ P x := by
  have h' : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  exact (h'.and (h.filter_mono nhdsWithin_le_nhds)).exists

theorem exists_cost_lt_one (hc : exitMass β r < 1) :
    ∃ p, 0 < p ∧ cost β r p < 1 := by
  have h : ContinuousAt (cost β r) 0 :=
    continuousAt_const.mul (continuousAt_id.mul continuousAt_const).rexp
  exact exists_above (h.tendsto.eventually_lt_const (by simpa [cost] using hc : cost β r 0 < 1))

end Simon

/-- Zero coupling and hence a nonempty high-temperature interval. -/
theorem G_zero_summable : Summable (G 0) := by
  apply Simon.summable_of_mass (r := 0) le_rfl
  simp [Simon.exitMass, Simon.charge]

/-- Summability is open to the right, including at zero coupling. -/
theorem exists_larger_summable {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ∃ γ, β < γ ∧ Summable (G γ) := by
  obtain ⟨r,hr⟩ := Simon.exists_mass_lt_one hβ hs
  obtain ⟨γ,hbg,hc⟩ := Simon.exists_above
    ((Simon.exitMass_continuousAt r β).tendsto.eventually_lt_const hr)
  exact ⟨γ,hbg,Simon.summable_of_mass (hβ.trans hbg.le) hc⟩

/-- Finite susceptibility implies exponential summability in ℓ¹ distance. -/
theorem G_exponential {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ∃ p, 0 < p ∧ Summable (fun x => expWeight p x * G β x) := by
  obtain ⟨r,hr⟩ := Simon.exists_mass_lt_one hβ hs
  obtain ⟨p,hp,hc⟩ := Simon.exists_cost_lt_one hr
  exact ⟨p,hp,Simon.summable_of_cost hβ hp.le hc⟩

end
end IsingLattice
