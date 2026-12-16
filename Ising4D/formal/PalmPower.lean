import Ising4D.formal.PalmLadder

/-!
# Uniform inverse estimates under the spin and geometric inputs

The constants precede β and the observation cutoff in the
quantifiers. The exponents can be chosen arbitrarily close to two
for the lower tail and to one quarter for the reciprocal error.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

variable {b D M H p σ : ℝ}

/-- All hypotheses at a single temperature and cutoff. -/
def Inputs (β A C M ε : ℝ) (U : ℕ) : Prop :=
  0 ≤ β ∧ Summable (G β) ∧ InfraredMajorant β A ∧ 0 ≤ C ∧ Slide β C ∧
    PowerMix β ε (growthCost A C) M U

theorem Inputs.growth (h : Inputs β A C M ε U) : Growth β (growthCost A C) :=
  PalmEstimate.growth h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1

theorem Inputs.mix (h : Inputs β A C M ε U) : PowerMix β ε (growthCost A C) M U :=
  h.2.2.2.2.2

theorem Inputs.restrict {V : ℕ} (h : Inputs β A C M ε U) (hv : V ≤ U) :
    Inputs β A C M ε V :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.mix.restrict hv⟩

theorem exists_ladder (h : Inputs β A C M ε U) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hD : 4 < D) (hb : LadderStart A (growthCost A C) M ε D b) :
    ∃ (n : ℕ) (R r : ℕ → ℕ), TailMesh β b (D^2) D R r n ∧ R n ≤ U ∧
      mass β U ≤ D * level b D n := by
  have hb' := zero_lt_one.trans_le hb.1.1
  rcases le_total b (mass β U) with ht|ht
  · obtain ⟨n,hn,hz⟩ := top_level hb' (by linarith : 1 < D) ht
    exact ⟨n,_,_,ladder h.1 h.2.1 h.2.2.1 h.growth h.mix hε hε' hD hb hn,
      cut_le _ _ _,hz⟩
  · refine ⟨0,fun _ => U,fun _ => U,fun _ hi => by omega,le_rfl,?_⟩
    simp only [level,pow_zero,mul_one]
    exact ht.trans (le_mul_of_one_le_left hb'.le (by linarith))

/-- The first-passage construction works for every cutoff, including
when the first required macroscopic level has not yet been reached. -/
theorem power_tail (A C M : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hσ : 0 ≤ σ) (hσ' : σ < 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ⦃β U⦄, Inputs β A C M ε U →
      ∀ u : ℝ, 0 < u → small β (box U) u ≤ B*(u/mass β U)^σ := by
  obtain ⟨D,hD,hgap⟩ := choose_ratio hσ'
  obtain ⟨b,hb⟩ := (LadderStart.eventually A (growthCost A C) M D hε hε').exists
  have hb' := zero_lt_one.trans_le hb.1.1
  have hp : 0 < D := by linarith
  let c := max (2*D^2) (max (D^σ) (b^σ))
  have h₁ : 2*D^2 ≤ c := le_max_left _ _
  have h₂ : D^σ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : b^σ ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hc : 0 ≤ c := (by positivity : 0 ≤ 2*D^2).trans h₁
  refine ⟨c*D^σ,by positivity,?_⟩
  intro β U h u hu
  obtain ⟨n,R,r,hl,hU,ht⟩ := exists_ladder h hε hε'.le hD hb
  exact tail_cutoff h.1 h.2.1 hb' (by linarith) hu hσ hσ'.le hgap (sq_nonneg _) h₁ h₂ h₃
    hl hU (zero_lt_one.trans_le (clock_lower h.1 h.2.1 U)) ht

theorem power_moment (A C M : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hp : 0 ≤ p) (hp' : p < 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ⦃β U⦄, Inputs β A C M ε U →
      mean β (fun P => (mass β U/commonCount (box U) P)^p) ≤ B := by
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hp'
  obtain ⟨c,hc,ht⟩ := power_tail A C M hε hε' (hp.trans hσ.le) hσ'
  refine ⟨max 0 (momentBudget c p σ),le_max_left _ _,?_⟩
  intro β U h
  exact (common_inverse h.1 h.2.1 U (zero_lt_one.trans_le (clock_lower h.1 h.2.1 U))
    hc hp hσ (ht h)).trans (le_max_right _ _)

private theorem choose_p (hε : 0 < ε) : ∃ p : ℝ, 1 ≤ p ∧ p < 2 ∧ 2-4*ε ≤ p :=
  ⟨max 1 (2-4*ε),le_max_left _ _,max_lt (by norm_num) (by linarith),le_max_right _ _⟩

theorem power_reciprocal (A C M : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ⦃β U⦄, Inputs β A C M ε U →
      Ample A (growthCost A C) M ε (mass β U) →
      |2 * visitBubble β U * mean β (fun P => 1/commonCount (box U) P) - 1| ≤
        B*(mass β U)^(-1/4+ε) := by
  obtain ⟨p,hp,hp',hpe⟩ := choose_p hε
  obtain ⟨b,hb,hm⟩ := power_moment A C M hε hε' (zero_le_one.trans hp) hp'
  refine ⟨(b+16856*2+4)/2,by positivity,?_⟩
  intro β U h ha
  obtain ⟨n,d,R,hd,hda,hn,hR,ht,hi,hf,_,hw⟩ :=
    exists_mesh h.1 h.2.1 h.2.2.1 h.growth h.mix hε hε'.le ha
  have hx := reciprocal_rate h.1 h.2.1 ha.1 hd hda hn hR
    (show weightSum β (box (R (n+1))) = mass β U by rw [ht]; rfl) hi hf hε.le
    hp hp'.le hpe (by norm_num) hb hw (by rw [ht]; exact hm h)
  rwa [ht] at hx

theorem power_full_reciprocal (A C M : ℝ) (hε : 0 < ε) (hε' : ε < 1) (hH : 2 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ⦃β U⦄, Inputs β A C M ε U →
      Ample A (growthCost A C) M ε (mass β U) →
      4*(infiniteBubble β - bubble (G β) U) ≤ mass β U →
      4*(infiniteBubble β - bubble (G β) U)/mass β U ≤ H*(mass β U)^(-1+ε) →
      |2*fullVisitBubble β * reciprocal β - 1| ≤ B*(mass β U)^(-1/4+ε) := by
  obtain ⟨p,hp,hp',hpe⟩ := choose_p hε
  obtain ⟨b,hb,hm⟩ := power_moment A C M hε hε' (zero_le_one.trans hp) hp'
  have hH' : 0 ≤ H := by linarith
  refine ⟨3*b+16858*H+4,by positivity,?_⟩
  intro β U h ha hs hc
  obtain ⟨n,d,R,hd,hda,hn,hR,ht,hi,hf,_,hw⟩ :=
    exists_mesh h.1 h.2.1 h.2.2.1 h.growth h.mix hε hε'.le ha
  have hu := zero_lt_one.trans_le ha.1
  exact full_reciprocal_rate h.1 h.2.1 ha.1 hd hda hn hR
    (show weightSum β (box (R (n+1))) = mass β U by rw [ht]; rfl) hi hf hε.le
    hp hp'.le hpe hH' hb (hw.trans (mul_le_mul_of_nonneg_right hH (by positivity)))
    (by rw [ht]; exact hm h) (by rwa [ht]) (by rwa [ht])

end
end IsingLattice.PalmEstimate
