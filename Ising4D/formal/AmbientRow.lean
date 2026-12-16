import Ising4D.formal.HitExitRate

/-!
# Full-lattice denominators in finite current comparisons

The normalizing factor stays fixed when the graph changes. The row at a
new root is evaluated for the same endpoint rule, with no recentering.
The three laws are a point source, a constant weight and a real tilt.
An additive real functional on the lattice represents the tilt vector.
-/

namespace IsingLattice

noncomputable section

open Real Finset IsingCurrent
open scoped Classical

variable {γ β B C : ℝ} {m : ℕ}

/-- Any finite current row with nonnegative strengths at most γ is
dominated by the corresponding unrestricted full-lattice sum. -/
theorem ambient_row_le (hγ : 0 ≤ γ) (S : Finset Site) (j : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (X : Set S) (z : S)
    (h : Site → ℝ) (hh : ∀ y, 0 ≤ h y) {F : ℝ}
    (hs : HasSum (fun y => G γ (y - z.val) * h y) F) :
    terminalRow (spinGraph S) j X z (fun y => h y.val) ≤ F := by
  rw [terminalRow_eq_sum]
  apply le_trans _ ((hs.summable.sum_le_tsum S
    (fun y _ => mul_nonneg (G_nonneg hγ _) (hh y))).trans_eq hs.tsum_eq)
  rw [← sum_coe_sort S]
  apply sum_le_sum
  intro y _
  rw [mul_comm]
  have hw : terminalWeight (fun v : S => h v.val) X z y ≤ h y.val := by
    unfold terminalWeight
    split
    · exact hh _
    · exact le_rfl
  exact mul_le_mul (spin_corr_le S j γ hj hγ hub z y) hw
    (terminalWeight_nonneg (fun _ => hh _) X z y) (G_nonneg hγ _)

/-- Fixed terminal y, with denominator at b even for a different root. -/
def fixedWeight (γ : ℝ) (b y : Site) : Site → ℝ :=
  fun x => if x = y then (G γ (y - b))⁻¹ else 0

theorem fixedWeight_nonneg (hγ : 0 ≤ γ) (b y x : Site) : 0 ≤ fixedWeight γ b y x := by
  unfold fixedWeight
  split
  · exact inv_nonneg.mpr (G_nonneg hγ _)
  · exact le_rfl

theorem fixedWeight_row (γ : ℝ) (b y z : Site) :
    HasSum (fun x => G γ (x-z) * fixedWeight γ b y x) (G γ (y-z) / G γ (y-b)) := by
  simpa only [fixedWeight,if_pos rfl,div_eq_mul_inv] using
    (hasSum_single (f := fun x => G γ (x-z) * fixedWeight γ b y x) y
      (fun x hx => by simp [fixedWeight,hx]))

theorem fixedWeight_mass (b y : Site) (hp : 0 < G γ (y-b)) :
    HasSum (fun x => G γ (x-b) * fixedWeight γ b y x) 1 := by
  simpa only [div_self hp.ne'] using fixedWeight_row γ b y b

theorem fixed_row_le (hγ : 0 ≤ γ) (S : Finset Site) (j : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (X : Set S) (z : S) (b y : Site) :
    terminalRow (spinGraph S) j X z (fun x => fixedWeight γ b y x.val) ≤
        G γ (y-z.val) / G γ (y-b) :=
  ambient_row_le hγ S j hj hub X z _ (fixedWeight_nonneg hγ b y) (fixedWeight_row γ b y _)

/-- Full-lattice susceptibility in a finite volume with any site mask. -/
theorem chi_row_le (hγ : 0 ≤ γ) (hs : Summable (G γ)) (S : Finset Site) (j : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (X : Set S) (z : S) :
    terminalRow (spinGraph S) j X z (fun _ => (chi γ)⁻¹) ≤ 1 := by
  have hp := zero_lt_one.trans_le (chi_ge_one hγ hs)
  apply ambient_row_le hγ S j hj hub X z (fun _ => (chi γ)⁻¹) (by intro; positivity)
  simpa only [G_row_tsum,mul_inv_cancel₀ hp.ne'] using
    ((G_row_summable hs z.val).hasSum.mul_right (chi γ)⁻¹)

def tiltedMass (γ : ℝ) (l : Site →+ ℝ) (v : Site) : ℝ :=
  G γ v * exp (l v)

def tiltPartition (γ : ℝ) (l : Site →+ ℝ) : ℝ :=
  ∑' v, tiltedMass γ l v

def tiltWeight (γ : ℝ) (l : Site →+ ℝ) (b y : Site) : ℝ :=
  exp (l (y-b)) / tiltPartition γ l

theorem tiltedMass_nonneg (hγ : 0 ≤ γ) (l : Site →+ ℝ) (v : Site) :
    0 ≤ tiltedMass γ l v := mul_nonneg (G_nonneg hγ v) (exp_pos _).le

theorem tiltWeight_nonneg (hγ : 0 ≤ γ) (l : Site →+ ℝ) (b y : Site) :
    0 ≤ tiltWeight γ l b y :=
  div_nonneg (exp_pos _).le (tsum_nonneg (tiltedMass_nonneg hγ l))

/-- Symmetrization also proves ordinary summability. The denominator
need not be comparable to χ from above. -/
theorem chi_le_tilt (hγ : 0 ≤ γ) (l : Site →+ ℝ) (hs : Summable (tiltedMass γ l)) :
    Summable (G γ) ∧ chi γ ≤ tiltPartition γ l := by
  have hneg : HasSum (fun v => tiltedMass γ l (-v)) (tiltPartition γ l) :=
    (Equiv.neg Site).hasSum_iff.mpr hs.hasSum
  have hadd := (hs.hasSum.add hneg).div_const 2
  have hle (v : Site) : G γ v ≤ (tiltedMass γ l v + tiltedMass γ l (-v)) / 2 := by
    rw [tiltedMass, tiltedMass, G_neg hγ, map_neg, ← mul_add]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    apply mul_le_mul_of_nonneg_left _ (G_nonneg hγ v)
    linarith only [add_one_le_exp (l v), add_one_le_exp (-l v)]
  have hG := hadd.summable.of_nonneg_of_le (G_nonneg hγ) hle
  refine ⟨hG, (hG.tsum_le_tsum hle hadd.summable).trans_eq ?_⟩
  rw [hadd.tsum_eq]
  unfold tiltPartition
  ring

theorem tiltPartition_pos (hγ : 0 ≤ γ) (l : Site →+ ℝ) (hs : Summable (tiltedMass γ l)) :
    0 < tiltPartition γ l := by
  obtain ⟨hG, ht⟩ := chi_le_tilt hγ l hs
  exact zero_lt_one.trans_le ((chi_ge_one hγ hG).trans ht)

theorem tiltWeight_row (hγ : 0 ≤ γ) (l : Site →+ ℝ) (hs : Summable (tiltedMass γ l))
    (b z : Site) :
    HasSum (fun y => G γ (y-z) * tiltWeight γ l b y) (exp (l (z-b))) := by
  have htrans : HasSum (fun y => tiltedMass γ l (y-z)) (tiltPartition γ l) :=
    (Equiv.subRight z).hasSum_iff.mpr hs.hasSum
  have hp := tiltPartition_pos hγ l hs
  have hu := (htrans.div_const (tiltPartition γ l)).mul_right (exp (l (z-b)))
  rw [div_self hp.ne',one_mul] at hu
  convert hu using 1
  funext y
  unfold tiltWeight tiltedMass
  rw [show y - b = y - z + (z - b) by abel, map_add, exp_add]
  ring

theorem tilt_row_le (hγ : 0 ≤ γ) (l : Site →+ ℝ) (hs : Summable (tiltedMass γ l))
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (X : Set S) (z : S) (b : Site) :
    terminalRow (spinGraph S) j X z (fun y => tiltWeight γ l b y.val) ≤ exp (l (z.val-b)) :=
  ambient_row_le hγ S j hj hub X z _ (tiltWeight_nonneg hγ l b) (tiltWeight_row hγ l hs b _)

/-- The sum in (hitbox) with no terminal denominator. -/
theorem hitbox_summed (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hγβ : γ ≤ β)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (o : Site) (a : S) (ha : 4*m ≤ radiusAt S o a) :
    (∑ y, supplementedHit (spinGraph S) j (hitRegion S o m) a y) ≤
      windowFactor B * (144 * C * chi γ) * ((m : ℝ)^2 * crossingLog m) /
        (1 + (radiusAt S o a : ℝ))^2 := by
  have hrow (z : S) (_ : radiusAt S o z ≤ 2*m) :
      terminalRow (spinGraph S) j ∅ z (fun _ => 1) ≤ chi γ := by
    apply ambient_row_le hγ S j hj hub ∅ z (fun _ => 1) (fun _ => zero_le_one)
    simpa only [mul_one,G_row_tsum] using (G_row_summable hs z.val).hasSum
  have hχ := zero_le_one.trans (chi_ge_one hγ hs)
  simpa [terminalWeight] using hitbox_row hβ hB hC hIR hm S j j hj le_rfl
    (fun e => (hub e).trans hγβ) o a ha ∅ (fun _ => 1) (fun _ => zero_le_one) hχ hrow

/-- A local bound on the tilt exponent controls the endpoint weight,
without any upper bound on the normalization of the tilted law. -/
theorem tiltWeight_le (hγ : 0 ≤ γ) (l : Site →+ ℝ) (hs : Summable (tiltedMass γ l))
    (b y : Site) {D : ℝ} (hl : l (y-b) ≤ D) :
    tiltWeight γ l b y ≤ exp D / chi γ := by
  obtain ⟨hG, ht⟩ := chi_le_tilt hγ l hs
  apply (div_le_div_of_nonneg_right (exp_le_exp.mpr hl) (tiltPartition_pos hγ l hs).le).trans
  exact div_le_div_of_nonneg_left (exp_pos _).le (zero_lt_one.trans_le (chi_ge_one hγ hG)) ht

end
end IsingLattice
