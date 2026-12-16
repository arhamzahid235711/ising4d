import Ising4D.formal.HitExitRate

/-!
# Short initial excursions in a weighted terminal law

Counting distinct vertices in a window suffices. The path before
entering the window may be arbitrarily long and visits may repeat.
The first result allows the centre of the spheres to differ from
the starting site, as required by the local-path comparison.
-/

namespace IsingLattice

noncomputable section

open Real Filter Finset IsingCurrent CurrentSwitch
open scoped Classical

variable {β A B C c F : ℝ} {m N p : ℕ}

theorem eventually_prefix_ready (h : SharpEnvelope β A B c) (p : ℕ) :
    ∀ᶠ m in atTop, CrossingReady β B m ∧ SoftTail β 32 m (p+8) B :=
  (eventually_crossingReady h).and (eventually_softTail h (by norm_num) _)

/-- All strengths in the first current may be reduced. The enlarged
system k used in the continuation can differ on either side of the
window. The estimate is uniform in the terminal mask X. -/
theorem translated_short_prefix (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (ht : SoftTail β 32 m (p+8) B)
    (S : Finset Site) (j k : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hjk : j ≤ k)
    (hub : ∀ e, j e ≤ β) (o : Site) (a : S) (X : Set S) (U : Finset S)
    (r : ℝ) (R : ℕ) (ha : radiusAt S o a ≤ R) (hR : R ≤ m)
    (hfar : ∀ z, radiusAt S o z = R → 2 * (m/16) ≤ spinDistance S z a)
    (hU : ∀ z, radiusAt S o z = R → ∀ v, spinDistance S z v ≤ m/16 → v ∈ U)
    (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) (hF : 0 ≤ F)
    (hrow : ∀ z, radiusAt S o z = R → terminalRow (spinGraph S) k ∅ z h ≤ F) :
    terminalObserve (spinGraph S) j X a h (fun _ n =>
        if ReachesHeight (spinGraph S) n U (r * crossingBudget m) a (radiusAt S o) m
        then 1 else 0) ≤ boxFactor * (exp r * (324 * B * C)) * F / (m : ℝ)^p := by
  let P := heightLevel (radiusAt S o) R
  have hsize : P.card ≤ (2*R+1)^4 := by
    apply card_in_box _ o R
    intro z hz
    exact ((mem_filter.mp hz).2 : radiusAt S o z = R).le
  have hcard := boxFactor_card hsize (by omega) hm.pos
  have hc := terminal_short_path (spinGraph S) j k X U P (crossingScale m)
    (r * crossingBudget m) a h
    (fun _ n => ReachesHeight (spinGraph S) n U (r * crossingBudget m) a (radiusAt S o) m)
    hj hjk (crossingScale_pos hm.pos).le hh
  have hcov (y : S) (n : Counts (bonds S)) (_ : (spinGraph S).boundary n = pair a y)
      (he : ReachesHeight (spinGraph S) n U (r * crossingBudget m) a (radiusAt S o) m) :
      ∃ z ∈ P, WindowPath (spinGraph S) n U (r * crossingBudget m) a z := by
    obtain ⟨b, hb, hp⟩ := he
    obtain ⟨z, hz, hj'⟩ := window_path_to_level _ n _ R a b _ _ (radiusAt_height S o)
      ha (hR.trans hb) hp
    exact ⟨z, by simp [P,heightLevel,hz], hj'⟩
  apply (hc hcov).trans
  have hs : crossingScale m * (r * crossingBudget m) = r := by
    rw [mul_left_comm,hm.scale_budget,mul_one]
  rw [hs]
  have hm' := hm.large
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm.pos
  let L := 324 * B * C / (m : ℝ)^(p+4)
  have hL : 0 ≤ L := by unfold L; positivity
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_with_card P _ hcard (mul_nonneg hL hF) ?_) (exp_pos r).le)
  · unfold L
    rw [pow_add]
    apply le_of_eq
    field_simp
    ring
  · intro z hz
    have hz' : radiusAt S o z = R := (mem_filter.mp hz).2
    have hb := collar_power (p := p+4) hm.pos hβ hB hC hIR ht S j U (m/16) z a hj hub
      (by omega) (by omega) (hfar z hz') (hU z hz')
    rw [IsingCurrent.pair_comm z a] at hb
    have h1 : (1 : ℝ) ≤ (1 + (spinDistance S z a : ℝ))^2 :=
      one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have h2 := le_mul_of_one_le_right (correlation_nonneg (spinGraph S) _ (pair a z)
      (soften_nonneg (windowCost (spinGraph S) U (crossingScale m)) hj)) h1
    have hleg := (le_div_iff₀ (by positivity : 0 < (m : ℝ)^(p+4))).mpr
      ((mul_le_mul_of_nonneg_right h2 (pow_nonneg hp.le (p+4))).trans hb)
    exact mul_le_mul hleg (hrow z hz')
      (terminalRow_nonneg _ _ _ _ _ (fun e => (hj e).trans (hjk e)) hh) hL

/-- The rounded annulus from a quarter to a half of the detector radius. -/
def detWindow (S : Finset Site) (o : Site) (N : ℕ) : Finset S :=
  heightBand (radiusAt S o) ((N+3)/4) (N/2)

/-- The exceptional mass in the first step of the local-path comparison.
The short path reaches radius N, while the charged mark is at 3N/8.
For p = 4 the hypothesis ht follows directly from hN.tail. -/
theorem detnear_short (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hN : CrossingReady β B N)
    (ht : SoftTail β 32 N (p+8) B)
    (S : Finset Site) (j k : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hjk : j ≤ k)
    (hub : ∀ e, j e ≤ β) (o : Site) (a : S) (ha : 8 * radiusAt S o a ≤ N)
    (X : Set S) (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) (hF : 0 ≤ F)
    (hrow : ∀ z, radiusAt S o z ≤ 2*N → terminalRow (spinGraph S) k ∅ z h ≤ F) :
    terminalObserve (spinGraph S) j X a h (fun _ n =>
        if ReachesHeight (spinGraph S) n (detWindow S o N) (crossingBudget N)
          a (radiusAt S o) N then 1 else 0) ≤ shortFactor B C * F / (N : ℝ)^p := by
  have hm := hN.large
  have hfar (z : S) (hz : radiusAt S o z = 3*N/8) : 2 * (N/16) ≤ spinDistance S z a := by
    have ht' := radiusAt_change S o z a
    omega
  have hU (z : S) (hz : radiusAt S o z = 3*N/8) (v : S) (hv : spinDistance S z v ≤ N/16) :
      v ∈ detWindow S o N := by
    have ht' := radiusAt_change S o z v
    simp only [detWindow,heightBand,mem_filter,mem_univ,true_and]
    omega
  simpa only [one_mul,shortFactor] using translated_short_prefix hβ hB hC hIR hN ht
    S j k hj hjk hub o a X (detWindow S o N) 1 (3*N/8) (by omega) (by omega) hfar hU h hh hF
    (fun z hz => hrow z (by omega))

/-- Arbitrary terminal version of (shortprefix). No distance restriction
on the terminal y is needed when the row is bounded on the sphere. -/
theorem short_prefix (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (ht : SoftTail β 32 m (p+8) B)
    (S : Finset Site) (j k : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hjk : j ≤ k)
    (hub : ∀ e, j e ≤ β) (a : S) (X : Set S) (r : ℝ)
    (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) (hF : 0 ≤ F)
    (hrow : ∀ z, spinDistance S a z = m → terminalRow (spinGraph S) k ∅ z h ≤ F) :
    terminalObserve (spinGraph S) j X a h (fun _ n =>
        if ReachesHeight (spinGraph S) n univ (r * crossingBudget m) a (spinDistance S a) m
        then 1 else 0) ≤ boxFactor * (exp r * (324 * B * C)) * F / (m : ℝ)^p := by
  apply translated_short_prefix hβ hB hC hIR hm ht S j k hj hjk hub a.val a X univ r m
    (by simp [radiusAt]) le_rfl _ (fun _ _ v _ => mem_univ v) h hh hF hrow
  intro z hz
  rw [spinDistance, maxRadius_symm]
  change 2 * (m/16) ≤ radiusAt S a.val z
  omega

/-- Fixed terminal version of (shortprefix), retaining the long leg
without division by its correlation. -/
theorem short_prefix_point (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (ht : SoftTail β 32 m (p+8) B)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (a y : S) (r : ℝ) (hy : 2*m ≤ spinDistance S a y) :
    observe (spinGraph S) j (pair a y) (fun n =>
        if ReachesHeight (spinGraph S) n univ (r * crossingBudget m) a (spinDistance S a) m
        then 1 else 0) ≤ boxFactor * (exp r * (324 * B * C)) *
          (4 * C / (1 + (spinDistance S a y : ℝ))^2) / (m : ℝ)^p := by
  let h := fun v : S => if v = y then (1:ℝ) else 0
  have hh (v : S) : 0 ≤ h v := by unfold h; split <;> simp
  have hr (z : S) (hz : spinDistance S a z = m) :
      terminalRow (spinGraph S) j ∅ z h ≤ 4 * C / (1 + (spinDistance S a y : ℝ))^2 := by
    have hpoint : terminalRow (spinGraph S) j ∅ z h =
        correlation (spinGraph S) j (pair z y) := by
      simp [terminalRow_eq_sum,terminalWeight,h,ite_mul]
    rw [hpoint]
    apply (spin_corr_le S j β hj hβ hub z y).trans
    apply (le_div_iff₀ (by positivity : 0 < (1 + (spinDistance S a y : ℝ))^2)).mpr
    exact infrared_far_leg hβ hIR a.val z.val y.val ((congrArg (2*·) hz).le.trans hy)
  have hw := short_prefix hβ hB hC hIR hm ht S j j hj le_rfl hub a ∅ r h hh (by positivity) hr
  simpa [terminalObserve_eq_sum,h,terminalWeight,ite_mul] using hw

end
end IsingLattice
