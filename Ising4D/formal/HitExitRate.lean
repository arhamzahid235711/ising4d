import Ising4D.formal.PartitionGap
import Ising4D.formal.HitExit

/-!
# Quantitative hits and exits on the four-dimensional lattice

A single geometric condition handles the two cases. A hit from far away
uses the distance of the root from the centre. An exit from nearby uses
the annulus scale itself. A continuation row bound may be supplied for
any nonnegative terminal rule. The source mass is never inverted.
-/

namespace IsingLattice

noncomputable section

open Real Filter Finset IsingCurrent CurrentSwitch
open scoped Classical

/-- The geometric data needed to charge a visit to T at a mark of P.
The collar around each such mark is internal to U up to its boundary. -/
structure WindowGeometry (S : Finset Site) (a : S) (m D : ℕ)
    (T : Set S) (U P : Finset S) : Prop where
  positive : 0 < D
  volume : (U.card : ℝ) ≤ boxFactor * (m : ℝ)^4
  marks : P ⊆ U
  distant : ∀ z ∈ U, D ≤ 12 * (1 + spinDistance S a z)
  margin : ∀ z ∈ P, 2 * (m/16) ≤ spinDistance S z a
  collar : ∀ z ∈ P, ∀ v, spinDistance S z v ≤ m/16 → v ∈ U
  cover : ∀ N, Touch (spinGraph S) N (· ∈ T) a →
    Touch (spinGraph S) N (· ∈ (P : Set S)) a

/-- The whole box and the middle annulus use these same height bands. -/
def hitRegion (S : Finset Site) (o : Site) (m : ℕ) : Set S :=
  {v | radiusAt S o v ≤ m}

def exitRegion (S : Finset Site) (o : Site) (m : ℕ) : Set S :=
  {v | m < radiusAt S o v}

theorem radiusAt_change (S : Finset Site) (o : Site) (z v : S) :
    radiusAt S o z ≤ radiusAt S o v + spinDistance S z v ∧
      radiusAt S o v ≤ radiusAt S o z + spinDistance S z v := by
  have h := maxRadius_triangle o v.val z.val
  rw [maxRadius_symm z.val v.val] at h
  exact ⟨h, maxRadius_triangle o z.val v.val⟩

theorem translated_band_card (S : Finset Site) (o : Site) (m r R : ℕ)
    (hm : 0 < m) (hR : R ≤ 4*m) :
    ((heightBand (radiusAt S o) r R).card : ℝ) ≤ boxFactor * (m : ℝ)^4 := by
  apply boxFactor_card _ hR hm
  apply card_in_box _ o R
  intro z hz
  exact (mem_filter.mp hz).2.2

theorem hit_geometry (S : Finset Site) (o : Site) (a : S) (m : ℕ)
    (hm : 0 < m) (ha : 4*m ≤ radiusAt S o a) :
    WindowGeometry S a m (1 + radiusAt S o a) (hitRegion S o m)
      (heightBand (radiusAt S o) 0 (2*m)) (heightBand (radiusAt S o) 0 m) := by
  refine ⟨by omega, translated_band_card _ _ _ _ _ hm (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [heightBand, mem_filter, mem_univ, true_and] at hz ⊢
    omega
  · intro z hz
    have h := radiusAt_change S o a z
    have hl := (mem_filter.mp hz).2.2
    omega
  · intro z hz
    have h := radiusAt_change S o z a
    have hl := (mem_filter.mp hz).2.2
    omega
  · intro z hz v hv
    have h := radiusAt_change S o z v
    have hl := (mem_filter.mp hz).2.2
    simp only [heightBand, mem_filter, mem_univ, true_and]
    omega
  · rintro N ⟨z, hz, hp⟩
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, hz⟩, hp⟩

theorem exit_geometry (S : Finset Site) (o : Site) (a : S) (m : ℕ)
    (hm : 16 ≤ m) (ha : 4 * radiusAt S o a ≤ m) :
    WindowGeometry S a m m (exitRegion S o m)
      (heightBand (radiusAt S o) ((m+2)/3) (3*m/4)) (heightLevel (radiusAt S o) (m/2)) := by
  refine ⟨by omega, translated_band_card _ _ _ _ _ (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [heightLevel,heightBand,mem_filter,mem_univ,true_and] at hz ⊢
    omega
  · intro z hz
    have h := radiusAt_change S o a z
    have hl := (mem_filter.mp hz).2.1
    omega
  · intro z hz
    have h := radiusAt_change S o z a
    have hl : radiusAt S o z = m/2 := (mem_filter.mp hz).2
    omega
  · intro z hz v hv
    have h := radiusAt_change S o z v
    have hl : radiusAt S o z = m/2 := (mem_filter.mp hz).2
    simp only [heightBand, mem_filter, mem_univ, true_and]
    omega
  · rintro N ⟨v, hv, hp⟩
    change m < radiusAt S o v at hv
    obtain ⟨z, hz, hj⟩ := Detector.hit_upper _ _ (radiusAt_height S o) N _ a v (m/2)
      (by omega) (by omega) hp
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,hj.relax fun _ he => Or.inl he⟩

/-- Common coefficient for the hit and exit single-leg prices. -/
def windowFactor (B : ℝ) : ℝ := boxFactor * (1 + exp 1 * (324 * B))

theorem windowFactor_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ windowFactor B := by
  unfold windowFactor boxFactor
  positivity

theorem window_two_prices {Q A F B m L : ℝ}
    (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hm : 1 ≤ m) (hL : 1 ≤ L) :
    Q * m^4 * (A * F) / (m^2 / L) +
      Q * m^4 * (exp 1 * (324 * B / m^8 * A) * F) ≤
    Q * (1 + exp 1 * (324 * B)) * (A * F) * (m^2 * L) := by
  have hm' := zero_lt_one.trans_le hm
  have hL' := zero_lt_one.trans_le hL
  have h1 : 1 / m^4 ≤ m^2 * L := by
    apply (div_le_one (by positivity : 0 < m^4)).mpr (one_le_pow₀ hm) |>.trans
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) hL
  calc
    _ = Q * (A * F) * (m^2 * L) + Q * exp 1 * (324 * B) * (A * F) * (1 / m^4) := by
      field_simp
      ring
    _ ≤ Q * (A * F) * (m^2 * L) + Q * exp 1 * (324 * B) * (A * F) * (m^2 * L) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = _ := by ring


variable {β B C : ℝ} {m D : ℕ}

theorem distance_charge {x A L : ℝ} {d : ℕ}
    (hx : 0 ≤ x) (hl : 0 < L) (hd : 0 < D) (h : D ≤ 12 * (1+d))
    (hb : x * (1 + (d : ℝ))^2 * L ≤ A) :
    x ≤ 144 * A / (D : ℝ)^2 / L := by
  have h' : (D : ℝ) ≤ 12 * (1 + (d : ℝ)) := by exact_mod_cast h
  rw [le_div_iff₀ hl, le_div_iff₀ (by positivity : 0 < (D : ℝ)^2)]
  calc
    _ ≤ x * L * (12 * (1 + (d : ℝ)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg D) h' 2) (mul_nonneg hx hl.le)
    _ = 144 * (x * (1 + (d : ℝ))^2 * L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)

theorem window_leg (hβ : 0 ≤ β) (hIR : InfraredMajorant β C)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (a z : S) (hd : 0 < D) (h : D ≤ 12 * (1 + spinDistance S a z)) :
    correlation (spinGraph S) j (pair a z) ≤ 144 * C / (D : ℝ)^2 := by
  have hc := distance_charge (G_nonneg hβ (z.val-a.val)) zero_lt_one hd h
    (show G β (z.val-a.val) * (1 + (spinDistance S a z : ℝ))^2 * 1 ≤ C from
      by rw [mul_one]; exact hIR _)
  rw [div_one] at hc
  exact (spin_corr_le S j β hj hβ hub a z).trans hc

theorem softened_window_leg (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (a z : S) (U : Finset S) (hd : 0 < D) (h : D ≤ 12 * (1 + spinDistance S a z))
    (hz : 2 * (m/16) ≤ spinDistance S z a)
    (hu : ∀ v, spinDistance S z v ≤ m/16 → v ∈ U) :
    correlation (spinGraph S) (soften j (windowCost (spinGraph S) U (crossingScale m)))
      (pair a z) ≤ 324 * B / (m : ℝ)^8 * (144 * C / (D : ℝ)^2) := by
  have hm' := hm.large
  have hc := collar_power (p := 8) hm.pos hβ hB hC hIR hm.tail S j U (m/16) z a hj hub
    (by omega) (by omega) hz hu
  have h' : D ≤ 12 * (1 + spinDistance S z a) := by
    rw [spinDistance, maxRadius_symm]
    exact h
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm.pos
  have hq := distance_charge (correlation_nonneg _ _ _ (soften_nonneg _ hj))
    (pow_pos hp 8) hd h' hc
  rw [IsingCurrent.pair_comm a z]
  exact hq.trans_eq (by ring)

/-- Arbitrary endpoint weights need only a row bound on the whole
window. The mask X excludes deleted terminals in the actual graph j.
The continuation row can be estimated on any larger system k. -/
theorem weighted_window_rate (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (S : Finset Site) (j k : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hjk : j ≤ k)
    (hub : ∀ e, j e ≤ β) (a : S) (X T : Set S) (U P : Finset S)
    (g : WindowGeometry S a m D T U P)
    (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) {F : ℝ} (hF : 0 ≤ F)
    (hrow : ∀ z ∈ U, terminalRow (spinGraph S) k ∅ z h ≤ F) :
    (∑ y, terminalWeight h X a y * supplementedHit (spinGraph S) j T a y) ≤
      windowFactor B * (144 * C / (D : ℝ)^2 * F) * ((m : ℝ)^2 * crossingLog m) := by
  have h0 := terminal_hit_price (spinGraph S) j k X T U P (crossingScale m)
    (crossingBudget m) a h hj hjk (crossingScale_pos hm.pos).le hm.budget_pos hh g.cover
  rw [hm.scale_budget] at h0
  apply h0.trans
  let A := 144 * C / (D : ℝ)^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hp := (Nat.cast_le.mpr (card_le_card g.marks) :
    (P.card : ℝ) ≤ U.card).trans g.volume
  have hr (z : S) := terminalRow_nonneg (spinGraph S) k ∅ z h
    (fun e => (hj e).trans (hjk e)) hh
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm.pos
  apply le_trans _ (window_two_prices boxFactor_pos.le hA hF hB hm' hm.log_one)
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ hm.budget_pos.le
    apply sum_with_card U _ g.volume (mul_nonneg hA hF)
    intro z hz
    exact mul_le_mul (window_leg hβ hIR S j hj hub a z g.positive (g.distant z hz))
      (hrow z hz) (hr z) hA
  · apply sum_with_card P _ hp (by positivity)
    intro z hz
    have hs := softened_window_leg hβ hB hC hIR hm S j hj hub a z U g.positive
      (g.distant z (g.marks hz)) (g.margin z hz) (g.collar z hz)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs (exp_pos _).le)
      (hrow z (g.marks hz)) (hr z) (by positivity)


/-- Both endpoints can be kept at their actual distances. -/
theorem window_point_rate (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (a y : S) (T : Set S) (U P : Finset S) {R : ℕ}
    (ga : WindowGeometry S a m D T U P) (gy : WindowGeometry S y m R T U P) :
    supplementedHit (spinGraph S) j T a y ≤
      windowFactor B * (144 * C / (D : ℝ)^2 * (144 * C / (R : ℝ)^2)) *
        ((m : ℝ)^2 * crossingLog m) := by
  let h := fun v : S => if v = y then (1:ℝ) else 0
  have hh (v : S) : 0 ≤ h v := by unfold h; split <;> simp
  have hr (z : S) (hz : z ∈ U) :
      terminalRow (spinGraph S) j ∅ z h ≤ 144 * C / (R : ℝ)^2 := by
    have hpoint : terminalRow (spinGraph S) j ∅ z h =
        correlation (spinGraph S) j (pair z y) := by
      simp [terminalRow_eq_sum,terminalWeight,h,ite_mul]
    rw [hpoint, IsingCurrent.pair_comm z y]
    exact window_leg hβ hIR S j hj hub y z gy.positive (gy.distant z hz)
  have hw := weighted_window_rate hβ hB hC hIR hm S j j hj le_rfl hub a ∅ T U P ga
    h hh (by positivity) hr
  simpa [h,terminalWeight,ite_mul] using hw

def hitExitFactor (B C : ℝ) : ℝ := windowFactor B * (144 * C)^2

/-- Equation (hitbox), including the bound on the single current. -/
theorem hitbox_rate (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (o : Site) (a y : S) (ha : 4*m ≤ radiusAt S o a) (hy : 4*m ≤ radiusAt S o y) :
    singleHit (spinGraph S) j (hitRegion S o m) a y ≤
      supplementedHit (spinGraph S) j (hitRegion S o m) a y ∧
    supplementedHit (spinGraph S) j (hitRegion S o m) a y ≤
      hitExitFactor B C * ((m : ℝ)^2 * crossingLog m) /
        (1 + (radiusAt S o a : ℝ))^2 / (1 + (radiusAt S o y : ℝ))^2 := by
  refine ⟨singleHit_le_supplemented _ _ _ _ _ hj, ?_⟩
  apply (window_point_rate hβ hB hC hIR hm S j hj hub a y _ _ _
    (hit_geometry S o a m hm.pos ha) (hit_geometry S o y m hm.pos hy)).trans_eq
  unfold hitExitFactor
  push_cast
  ring

/-- Equation (exitbox) at the rounded middle level and the window
ceil(m/3) through floor(3m/4). -/
theorem exitbox_rate (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (o : Site) (a y : S) (ha : 4 * radiusAt S o a ≤ m) (hy : 4 * radiusAt S o y ≤ m) :
    singleHit (spinGraph S) j (exitRegion S o m) a y ≤
      supplementedHit (spinGraph S) j (exitRegion S o m) a y ∧
    supplementedHit (spinGraph S) j (exitRegion S o m) a y ≤
      hitExitFactor B C * crossingLog m / (m : ℝ)^2 := by
  refine ⟨singleHit_le_supplemented _ _ _ _ _ hj, ?_⟩
  apply (window_point_rate hβ hB hC hIR hm S j hj hub a y _ _ _
    (exit_geometry S o a m hm.large ha) (exit_geometry S o y m hm.large hy)).trans_eq
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm.pos
  unfold hitExitFactor
  field_simp
  ring

/-- The hit bound summed against any fixed terminal rule, with a deletion
mask and a bound on the continuation row only in the relevant window. -/
theorem hitbox_row (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (S : Finset Site) (j k : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hjk : j ≤ k)
    (hub : ∀ e, j e ≤ β) (o : Site) (a : S) (ha : 4*m ≤ radiusAt S o a)
    (X : Set S) (h : S → ℝ) (hh : ∀ y, 0 ≤ h y) {F : ℝ} (hF : 0 ≤ F)
    (hrow : ∀ z, radiusAt S o z ≤ 2*m → terminalRow (spinGraph S) k ∅ z h ≤ F) :
    (∑ y, terminalWeight h X a y * supplementedHit (spinGraph S) j (hitRegion S o m) a y) ≤
      windowFactor B * (144 * C * F) * ((m : ℝ)^2 * crossingLog m) /
        (1 + (radiusAt S o a : ℝ))^2 := by
  apply (weighted_window_rate hβ hB hC hIR hm S j k hj hjk hub a X _ _ _
    (hit_geometry S o a m hm.pos ha) h hh hF
    (fun z hz => hrow z (mem_filter.mp hz).2.2)).trans_eq
  push_cast
  ring

end
end IsingLattice
