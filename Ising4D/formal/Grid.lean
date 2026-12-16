import Ising4D.formal.WindowMarks
import Ising4D.formal.UniformTerminal
import Ising4D.formal.SpinProfile

/-!
# Integer bands with four successive separations

A band starting at r has detector Dr, marks between D²r and D³r,
and outside cutoff D⁴r. The next band starts there. No rounding of
a lattice radius is required. The construction uses the actual
free spin correlations in the mark normalisations.
-/

namespace IsingLattice.Grid

noncomputable section

open IsingCurrent CurrentSwitch Finset Real
open scoped Classical

def level (D m i : ℕ) : ℕ := (D^4)^i*m

def window (S : Finset Site) (o : Site) (γ : ℝ) (D m i : ℕ) : MarkerBand S where
  inner := level D m i
  detector := D * level D m i
  outer := level D m (i+1)
  lower := D^2 * level D m i
  sites := windowSites S o (D^2 * level D m i) (D^3 * level D m i)
  weight := fun _ => (bandMass γ (D^2 * level D m i) (D^3 * level D m i))⁻¹

/-- Data shared by an entire series. The gap hypothesis applies at
the upper temperature on every radius at least m. -/
structure Mesh (γ B C c : ℝ) (D m M k : ℕ) : Prop where
  temperature : γ ∈ Set.Icc 0 betaC
  start : 1 ≤ m
  step : 32 ≤ D
  count : 0 < k
  room : D^2 * level D m k ≤ M
  logarithm : log (2+(M:ℝ)) ≤ D
  width : 328*C ≤ c*D
  positive : 0 < c
  coarse : CoarseSpin γ c M
  ready : ∀ a b : ℕ, m ≤ a → 32*a ≤ b → GapScale betaC B C a b

variable {γ B C c : ℝ} {D m M i j k : ℕ} {S : Finset Site} {o : Site}

@[simp] theorem level_zero (D m : ℕ) : level D m 0 = m := by simp [level]

theorem level_succ (D m i : ℕ) : level D m (i+1) = D^4 * level D m i := by
  rw [level,level,pow_succ',mul_assoc]

theorem level_mono (hD : 1 ≤ D) (m : ℕ) : Monotone (level D m) :=
  monotone_nat_of_le_succ fun i => by
    rw [level_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)

theorem level_lower (hD : 1 ≤ D) (m i : ℕ) : m ≤ level D m i :=
  (level_zero D m).symm.le.trans (level_mono hD m (Nat.zero_le _))

theorem Mesh.large (u : Mesh γ B C c D m M k) : 1 ≤ D := by have := u.step; omega

theorem Mesh.end_le (u : Mesh γ B C c D m M k) : level D m k ≤ M :=
  le_trans (Nat.le_mul_of_pos_left _ (pow_pos u.large 2)) u.room

theorem Mesh.first (u : Mesh γ B C c D m M k) :
    GapScale betaC B C m (D*m) :=
  u.ready _ _ le_rfl (Nat.mul_le_mul_right _ u.step)

theorem Mesh.last (u : Mesh γ B C c D m M k) :
    GapScale betaC B C (level D m k) M :=
  u.ready _ _ (level_lower u.large _ _)
    ((Nat.mul_le_mul_right _ (u.step.trans (le_self_pow₀ u.large (by decide : 2 ≠ 0)))).trans
      u.room)

theorem Mesh.mono (u : Mesh γ B C c D m M k) {i j : ℕ} (h : i ≤ j) :
    level D m i ≤ level D m j := level_mono u.large m h

theorem Mesh.pos (u : Mesh γ B C c D m M k) (i : ℕ) : 0 < level D m i :=
  u.start.trans (level_lower u.large _ _)

theorem Mesh.detector (u : Mesh γ B C c D m M k) (i : ℕ) :
    level D m i ≤ D * level D m i := Nat.le_mul_of_pos_left _ u.large

theorem Mesh.low (u : Mesh γ B C c D m M k) (i : ℕ) :
    D * level D m i ≤ D^2 * level D m i :=
  Nat.mul_le_mul_right _ (le_self_pow₀ u.large (by decide : 2 ≠ 0))

theorem Mesh.high (u : Mesh γ B C c D m M k) (i : ℕ) :
    D^2 * level D m i ≤ D^3 * level D m i :=
  Nat.mul_le_mul_right _ (pow_le_pow_right₀ u.large (by decide : 2 ≤ 3))

theorem Mesh.after (u : Mesh γ B C c D m M k) (i : ℕ) :
    32*(D^3 * level D m i) ≤ level D m (i+1) := by
  rw [level_succ,pow_succ' D 3,mul_assoc]
  exact Nat.mul_le_mul_right _ u.step

theorem Mesh.upper (u : Mesh γ B C c D m M k) (i : ℕ) :
    D^3 * level D m i ≤ level D m (i+1) := by have := u.after i; omega

theorem Mesh.ceiling (u : Mesh γ B C c D m M k) (hi : i < k) :
    D^3 * level D m i ≤ level D m k := (u.upper i).trans (u.mono hi)

theorem Mesh.spin (u : Mesh γ B C c D m M k) (hi : i < k) :
    SpinWindow γ C c (D^2 * level D m i) (D^3 * level D m i) := by
  have hd := u.large
  have hu := (u.ceiling hi).trans u.end_le
  have hm := u.pos i
  have hb := u.first.infrared.lower u.temperature.1 u.temperature.2
  apply SpinWindow.of_width u.temperature.1 u.positive (Nat.one_le_iff_ne_zero.mpr (by positivity)) (u.high i)
    hb (u.coarse.restrict hu) (J := D) _ u.width
  · rw [← Nat.cast_mul,show D^2 * level D m i * D = D^3 * level D m i by ring]
    exact le_add_of_nonneg_left zero_le_one
  · have h : D ≤ D^3 * level D m i :=
      (le_self_pow₀ u.large (by decide : 3 ≠ 0)).trans (Nat.le_mul_of_pos_right _ hm)
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_left zero_le_one)
  · exact (log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hu) 2)).trans u.logarithm

theorem Mesh.range (u : Mesh γ B C c D m M k) (S : Finset Site) (o : Site) :
    BandRange S m M (D*m) (level D m k) betaC B C (window S o γ D m) k :=
  ⟨u.first,u.last,fun _ _ => level_lower u.large _ _,fun _ hi => u.mono hi,
    fun _ _ => Nat.mul_le_mul_left _ (level_lower u.large _ _)⟩

theorem Mesh.mark_lower (u : Mesh γ B C c D m M k) {z : S}
    (hz : z ∈ (window S o γ D m i).sites) :
    D^2 * m ≤ radiusAt S o z :=
  (Nat.mul_le_mul_left _ (level_lower u.large _ _)).trans (windowSites_mem.mp hz).1.le

theorem Mesh.mark_upper (u : Mesh γ B C c D m M k) (hi : i < k) {z : S}
    (hz : z ∈ (window S o γ D m i).sites) :
    radiusAt S o z ≤ level D m k :=
  (windowSites_mem.mp hz).2.trans (u.ceiling hi)

theorem Mesh.positive_weight (u : Mesh γ B C c D m M k) (hi : i < k) :
    (window S o γ D m i).Positive :=
  fun _ _ => inv_nonneg.mpr (u.spin hi).mass_pos.le

theorem Mesh.geometry (u : Mesh γ B C c D m M k) (hi : i < k) {a : S}
    (ha : radiusAt S o a ≤ m) :
    BandGeometry S o a betaC B C (window S o γ D m i) := by
  have hm := level_lower u.large m i
  refine ⟨u.ready _ _ hm ?_,u.ready _ _ (hm.trans (u.detector i)) ?_,
    ha.trans hm,u.detector i,fun _ hz => (windowSites_mem.mp hz).1.le,?_,
    u.positive_weight hi⟩
  · exact (Nat.mul_le_mul_left 32 ((u.detector i).trans ((u.low i).trans (u.high i)))).trans
      (u.after i)
  · change 32*(D*level D m i) ≤ D^2*level D m i
    rw [sq,mul_assoc]
    exact Nat.mul_le_mul_right _ u.step
  · intro z hz
    apply le_trans _ (u.after i)
    exact Nat.mul_le_mul (by decide) (windowSites_mem.mp hz).2

/-- The measure used at each band is the actual homogeneous row
restricted to the chosen integer window. -/
def Mesh.series (u : Mesh γ B C c D m M k)
    (hS : ContainsTranslated S o (level D m k)) (T α : ℝ)
    (hT : 0 < T) (hα : 0 ≤ α) (hα' : α ≤ 1) (hs : α*T ≤ 1) :
    AnnularSeries S o m M betaC γ B C where
  k := k
  l := D*m
  r := level D m k
  b := window S o γ D m
  T := T
  α := α
  strength := u.temperature.1
  upper := u.temperature.2
  cap := hT
  rate := hα
  rate_le := hα'
  scaled := hs
  cuts := u.range S o
  order _ _ _ hj := u.mono hj
  positive _ hi := u.positive_weight hi
  spin _ hi _ hz :=
    u.coarse.positive u.positive _ ((u.mark_upper hi hz).trans u.end_le)
  normalized _ hi := (u.spin hi).normalized (hS.restrict (u.ceiling hi))

end
end IsingLattice.Grid
