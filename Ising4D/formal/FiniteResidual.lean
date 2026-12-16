import Ising4D.formal.PrefixLaw

/-!
# From finite current insertions to the residual estimate

The finite row at a displaced root need not be one. For a deterministic
terminal, global volume truncation can even make its unnormalised mass
zero. Correct each residual by adding one minus its own finite row.
It then starts exactly at one, and all recurrence identities are
unchanged. A bound on row errors is used only in the insertion estimate
and in removing this additive correction at the end.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset Real
open scoped Classical

variable {E V Y : Type*}

/-- Routing after a finite number of insertions. In the lattice
application u z is the full reference spin correlation at the mark.
Only sites in the band carry nonzero routing probability. The value of
next at all other sites can be any admissible endpoint. -/
structure LandingPlan (V Y : Type*) (b : ℕ → MarkerBand V) (k : ℕ) where
  W : Y → V → ℝ
  u : V → ℝ
  admissible : ℕ → Set Y
  next : ℕ → V → Y
  positive : ∀ i < k, (b i).Positive
  u_nonneg : ∀ i < k, ∀ z ∈ (b i).sites, 0 ≤ u z
  normalized : ∀ i < k, ∑ z ∈ (b i).sites, (b i).weight z * u z = 1
  nested : ∀ i < k, admissible (i+1) ⊆ admissible i
  landing : ∀ i < k, ∀ z, next i z ∈ admissible i
  point : ∀ i < k, ∀ z ∈ (b i).sites, ∀ y,
    u z * W (next i z) y = if y = z then 1 else 0

variable {b : ℕ → MarkerBand V} {k : ℕ}

def LandingPlan.mu (s : LandingPlan V Y b k) (i : ℕ) (z : V) : ℝ :=
  if z ∈ (b i).sites then (b i).weight z * s.u z else 0

theorem LandingPlan.mu_nonneg (s : LandingPlan V Y b k) (i : ℕ) (hi : i < k)
    (z : V) : 0 ≤ s.mu i z := by
  unfold LandingPlan.mu
  split
  next hz => exact mul_nonneg (s.positive i hi z hz) (s.u_nonneg i hi z hz)
  · exact le_rfl

variable [Fintype V]

theorem LandingPlan.mu_sum (s : LandingPlan V Y b k) (i : ℕ) (hi : i < k) :
    ∑ z, s.mu i z = 1 := by
  simpa [LandingPlan.mu,← sum_filter] using s.normalized i hi

/-- The two row errors are paid before the summation. A short
correlation u may be arbitrarily small. -/
theorem corrected_price {u q x t v η : ℝ} (hu : 0 ≤ u) (hq : q = u*x)
    (hx : 0 ≤ x) (hxv : x ≤ v) (hv : |v-1| ≤ η) (ht : |t-1| ≤ η) :
    |q*t - u*(x + (1-v))| ≤ u * (η*(1+η) + η) := by
  have hη := (abs_nonneg _).trans ht
  have hx' : x ≤ 1+η := hxv.trans (by linarith only [(abs_le.mp hv).2])
  rw [hq,show u*x*t - u*(x+(1-v)) = u * ((t-1)*x+(v-1)) by ring,
    abs_mul,abs_of_nonneg hu]
  apply mul_le_mul_of_nonneg_left _ hu
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hx]
  exact add_le_add (mul_le_mul ht hx' hx hη) hv

variable [Fintype E] [DecidableEq V]

def correctedPrefix (G : Bonds E V) (J : E → ℝ) (a : V) (h : V → ℝ) (d : V → ℕ)
    (b : ℕ → MarkerBand V) (T α : ℝ) (i : ℕ) : ℝ :=
  prefixMass G J ∅ a h d b T α i + (1 - terminalRow G J ∅ a h)

def prefixArm (G : Bonds E V) (J : E → ℝ) (a : V) (d : V → ℕ)
    (b : ℕ → MarkerBand V) (T α : ℝ) (i : ℕ) (z : V) : ℝ :=
  observe G J (pair a z) (prefixWeight G J d b T α i)

/-- De-normalise a point terminal by multiplication alone. -/
theorem LandingPlan.point_prefix (s : LandingPlan V Y b k)
    (G : Bonds E V) (J : E → ℝ) (a : V) (d : V → ℕ) (T α : ℝ)
    (i : ℕ) (hi : i < k) (z : V) (hz : z ∈ (b i).sites) :
    prefixArm G J a d b T α i z =
      s.u z * prefixMass G J ∅ a (s.W (s.next i z)) d b T α i := by
  rw [prefixMass_eq,terminalObserve_eq_sum,mul_sum]
  simp [terminalWeight,← mul_assoc,s.point i hi z hz,ite_mul,prefixArm]

/-- Tested split term on one graph with all terminal labels allowed. -/
def splitPrefix (G : Bonds E V) (J : E → ℝ) (a : V) (h : V → ℝ) (d : V → ℕ)
    (b : ℕ → MarkerBand V) (T α : ℝ) (i : ℕ) : ℝ :=
  ∑ z ∈ (b i).sites, (b i).weight z *
    (prefixArm G J a d b T α i z * terminalRow G J ∅ z h)

variable {T α η ε : ℝ}

theorem LandingPlan.corrected_insertion (s : LandingPlan V Y b k)
    (G : Bonds E V) (J : E → ℝ) (a : V) (h : V → ℝ) (d : V → ℕ)
    (i : ℕ) (hi : i < k)
    (hJ : ∀ e, 0 ≤ J e) (hT : 0 ≤ T) (hα : 0 ≤ α) (hc : α*T ≤ 1)
    (hw : ∀ z ∈ (b i).sites, ∀ y, 0 ≤ s.W (s.next i z) y)
    (hv : ∀ z ∈ (b i).sites, |terminalRow G J ∅ a (s.W (s.next i z)) - 1| ≤ η)
    (ht : ∀ z ∈ (b i).sites, |terminalRow G J ∅ z h - 1| ≤ η) :
    |splitPrefix G J a h d b T α i -
      ∑ z, s.mu i z * correctedPrefix G J a (s.W (s.next i z)) d b T α i| ≤
      η*(1+η) + η := by
  have he (z) : s.mu i z * correctedPrefix G J a (s.W (s.next i z)) d b T α i =
      if z ∈ (b i).sites then (b i).weight z * (s.u z *
        correctedPrefix G J a (s.W (s.next i z)) d b T α i) else 0 := by
    unfold LandingPlan.mu
    split <;> simp [mul_assoc]
  simp_rw [he]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,splitPrefix,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (le_of_eq (show (∑ z ∈ (b i).sites, (b i).weight z * s.u z *
      (η*(1+η)+η)) = _ by rw [← sum_mul,s.normalized i hi,one_mul]))
  apply sum_le_sum
  intro z hz
  rw [← mul_sub,abs_mul,abs_of_nonneg (s.positive i hi z hz),mul_assoc]
  have hb := prefixMass_bounds G J ∅ a (s.W (s.next i z)) d b i hJ (hw z hz)
    (fun j hj => s.positive j (hj.trans hi)) hT hα hc
  exact mul_le_mul_of_nonneg_left (corrected_price (s.u_nonneg i hi z hz)
    (s.point_prefix G J a d T α i hi z hz) hb.1 hb.2 (hv z hz) (ht z hz))
    (s.positive i hi z hz)

/-- This is a concrete construction of Estimates. Its last hypothesis
is the tested comparison between the two actual finite current
integrals. It will be supplied by the lattice insertion theorem. The
three row hypotheses are stated independently. -/
def LandingPlan.finiteEstimates (s : LandingPlan V Y b k)
    (G : Bonds E V) (J : E → ℝ) (a : V) (d : V → ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hT : 0 ≤ T) (hα : 0 ≤ α) (hα' : α ≤ 1) (hc : α*T ≤ 1)
    (he : 0 ≤ ε) (hη : 0 ≤ η)
    (hw : ∀ i ≤ k, ∀ y ∈ s.admissible i, ∀ z, 0 ≤ s.W y z)
    (hv : ∀ i ≤ k, ∀ y ∈ s.admissible i, |terminalRow G J ∅ a (s.W y) - 1| ≤ η)
    (ht : ∀ i < k, ∀ y ∈ s.admissible (i+1), ∀ z ∈ (b i).sites,
      |terminalRow G J ∅ z (s.W y) - 1| ≤ η)
    (hins : ∀ i < k, ∀ y ∈ s.admissible (i+1),
      |prefixLoad G J ∅ a (s.W y) d b T α i (fun _ _ => 1) -
        splitPrefix G J a (s.W y) d b T α i| ≤ ε) :
    IsingResidual.Estimates Y V k α (ε + (η*(1+η) + η)) where
  S := s.admissible
  P i y := correctedPrefix G J a (s.W y) d b T α i
  L i y := prefixLoad G J ∅ a (s.W y) d b T α i (fun _ _ => 1)
  mu := s.mu
  next := s.next
  a0 := hα
  a1 := hα'
  err := by positivity
  prob := s.mu_sum
  nonneg := s.mu_nonneg
  start y _ := by rw [correctedPrefix,prefixMass_zero]; ring
  nested := s.nested
  landing := s.landing
  recur i hi y _ := by
    have hstep := prefixObserve_step G J ∅ a (s.W y) d b i (fun _ _ => 1)
      hJ (fun j hj => s.positive j (lt_of_lt_of_le hj hi)) hT hα hc
      (fun _ _ => le_of_eq abs_one)
    unfold correctedPrefix prefixMass
    rw [hstep]
    ring
  insert i hi y hy := by
    apply (abs_sub_le _ _ _).trans
    exact add_le_add (hins i hi y hy)
      (s.corrected_insertion G J a (s.W y) d i hi hJ hT hα hc
        (fun z _ => hw i hi.le _ (s.landing i hi z))
        (fun z _ => hv i hi.le _ (s.landing i hi z))
        (ht i hi y hy))

/-- Geometric approximation and final remainder for actual unnormalised
rows, with the finite-volume correction visible on the right. -/
theorem LandingPlan.finite_remainder (s : LandingPlan V Y b k)
    (G : Bonds E V) (J : E → ℝ) (a : V) (d : V → ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hT : 0 ≤ T) (hα : 0 ≤ α) (hα' : α ≤ 1) (hc : α*T ≤ 1)
    (he : 0 ≤ ε) (hη : 0 ≤ η)
    (hw : ∀ i ≤ k, ∀ y ∈ s.admissible i, ∀ z, 0 ≤ s.W y z)
    (hv : ∀ i ≤ k, ∀ y ∈ s.admissible i, |terminalRow G J ∅ a (s.W y) - 1| ≤ η)
    (ht : ∀ i < k, ∀ y ∈ s.admissible (i+1), ∀ z ∈ (b i).sites,
      |terminalRow G J ∅ z (s.W y) - 1| ≤ η)
    (hins : ∀ i < k, ∀ y ∈ s.admissible (i+1),
      |prefixLoad G J ∅ a (s.W y) d b T α i (fun _ _ => 1) -
        splitPrefix G J a (s.W y) d b T α i| ≤ ε) :
    (∀ i ≤ k, ∀ y ∈ s.admissible i,
      |prefixMass G J ∅ a (s.W y) d b T α i - (1-α)^i| ≤
        (i:ℝ)^2 * α * (ε + (η*(1+η) + η)) + η) ∧
    (∀ y ∈ s.admissible k, prefixMass G J ∅ a (s.W y) d b T α k ≤
      exp (-(k:ℝ)*α) + (k:ℝ)^2 * α * (ε + (η*(1+η) + η)) + η) := by
  let E' := s.finiteEstimates G J a d hJ hT hα hα' hc he hη hw hv ht hins
  have hcorr (i : ℕ) (y : Y) :
      prefixMass G J ∅ a (s.W y) d b T α i =
        E'.P i y + (terminalRow G J ∅ a (s.W y) - 1) := by
    change _ = correctedPrefix G J a (s.W y) d b T α i + _
    unfold correctedPrefix
    ring
  constructor
  · intro i hi y hy
    rw [hcorr,add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add
      (E'.geometric_approximation i hi (y := y) hy) (hv i hi y hy))
  · intro y hy
    rw [hcorr]
    exact add_le_add (E'.remainder_bound (y := y) hy)
      ((le_abs_self _).trans (hv k le_rfl y hy))

end
end IsingCurrent
