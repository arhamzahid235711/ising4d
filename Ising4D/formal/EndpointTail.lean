import Ising4D.formal.EndpointReduction

/-!
# From a bounded endpoint comparison to a quadratic defect

For a level R the only bounded test we need is min(Vᵢ²,R)/R. The tails of
both laws have the same unrestricted sixteenth-moment majorant after
division by q. The two errors are nonnegative, so their difference costs
at most one such majorant. This step makes the inverse-q loss explicit.
-/

namespace IsingLattice.Endpoint
noncomputable section
open Finset Filter Thermal
open scoped Topology

variable {β R η : ℝ} {K : Kernel}

/-- Normalised clipping of the chosen coordinate square. -/
def clipSquare (i : Fin 4) (R : ℝ) (v : Site) :=
  min (coordinatePower i 2 v) R / R

theorem clipSquare_bound (i : Fin 4) (hR : 0 < R) (v : Site) :
    |clipSquare i R v| ≤ 1 := by
  have hn : 0 ≤ coordinatePower i 2 v := sq_nonneg _
  unfold clipSquare
  rw [abs_of_nonneg (div_nonneg (le_min hn hR.le) hR.le)]
  exact (div_le_one hR).mpr (min_le_right _ _)

theorem clipSquare_tail (i : Fin 4) (hR : 0 < R) (v : Site) :
    0 ≤ coordinatePower i 2 v - R * clipSquare i R v ∧
    coordinatePower i 2 v - R * clipSquare i R v ≤ coordinatePower i 16 v / R^7 := by
  rw [clipSquare, mul_div_cancel₀ _ hR.ne']
  have hn : 0 ≤ coordinatePower i 2 v := sq_nonneg _
  have he : coordinatePower i 16 v = coordinatePower i 2 v * (coordinatePower i 2 v)^7 := by
    unfold coordinatePower
    ring
  refine ⟨sub_nonneg.mpr (min_le_left _ _),?_⟩
  rw [he, le_div_iff₀ (pow_pos hR 7)]
  rcases le_total R (coordinatePower i 2 v) with h|h
  · rw [min_eq_right h]
    exact mul_le_mul (sub_le_self _ hR.le) (pow_le_pow_left₀ hR.le h _)
      (pow_nonneg hR.le _) hn
  · rw [min_eq_left h, sub_self, zero_mul]
    exact mul_nonneg hn (pow_nonneg hn _)

theorem clip_mass (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β)) (hR : 0 < R)
    (hn : ∀ a x b y, 0 ≤ K a x b y)
    (hu : ∀ a x b y, K a x b y ≤ majorant (G β) a x b y) (e : Site) :
    0 ≤ testMass K (coordinatePower i 2) e - R * testMass K (clipSquare i R) e ∧
    testMass K (coordinatePower i 2) e - R * testMass K (clipSquare i R) e ≤
      testMass (majorant (G β)) (coordinatePower i 16) e / R^7 := by
  have h2 := tested_summable hn hu
    (endpoint_polynomial_summable hβ hs zero_le_one (coordinatePower_bound i 2)) e
  have hf := tested_summable hn hu
    (majorant_bounded (G_nonneg hβ) hs (clipSquare_bound i hR)) e
  have h16 := endpoint_polynomial_summable hβ hs zero_le_one (coordinatePower_bound i 16) e
  have hm (p : Site × Site) :
      0 ≤ tested K (coordinatePower i 2) e p - R * tested K (clipSquare i R) e p ∧
      tested K (coordinatePower i 2) e p - R * tested K (clipSquare i R) e p ≤
        tested (majorant (G β)) (coordinatePower i 16) e p / R^7 := by
    obtain ⟨h0,h1⟩ := clipSquare_tail i hR (p.1 - p.2)
    have h16' : 0 ≤ coordinatePower i 16 (p.1 - p.2) := by unfold coordinatePower; positivity
    simp only [tested, ← mul_assoc, ← sub_mul, ← div_mul_eq_mul_div]
    exact ⟨mul_nonneg h0 (hn _ _ _ _),
      mul_le_mul h1 (hu _ _ _ _) (hn _ _ _ _) (div_nonneg h16' (pow_pos hR _).le)⟩
  unfold testMass
  rw [← tsum_mul_left, ← h2.tsum_sub (hf.mul_left R), ← tsum_div_const]
  exact ⟨tsum_nonneg fun p => (hm p).1,
    (h2.sub (hf.mul_left R)).tsum_le_tsum (fun p => (hm p).2) (h16.div_const _)⟩

def avg (β : ℝ) (K : Kernel) (φ : Site → ℝ) :=
  directions (testMass K φ) / (8 * (chi β)^2)

theorem clip_avg (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β)) (hR : 0 < R)
    (hn : ∀ a x b y, 0 ≤ K a x b y)
    (hu : ∀ a x b y, K a x b y ≤ majorant (G β) a x b y) :
    0 ≤ avg β K (coordinatePower i 2) - R * avg β K (clipSquare i R) ∧
    avg β K (coordinatePower i 2) - R * avg β K (clipSquare i R) ≤
      unrestrictedEndpoint β (coordinatePower i 16) / R^7 := by
  let f := testMass K (coordinatePower i 2)
  let g := testMass K (clipSquare i R)
  let k := testMass (majorant (G β)) (coordinatePower i 16)
  let u := fun e => f e - R*g e
  have h (e) : 0 ≤ u e ∧ u e ≤ k e / R^7 := clip_mass i hβ hs hR hn hu e
  have hpos : 0 ≤ directions u :=
    sum_nonneg fun _ _ => add_nonneg (h _).1 (h _).1
  have he : directions u = directions f - R * directions g := by
    unfold directions u
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have he' : directions (fun e => k e / R^7) = directions k / R^7 := by
    simp only [directions, div_eq_mul_inv, ← add_mul, sum_mul]
  have hle := (directions_mono fun e => (h e).2).trans_eq he'
  change 0 ≤ directions f / _ - R * (directions g / _) ∧
    directions f / _ - R * (directions g / _) ≤ directions k / _ / R^7
  rw [← mul_div_assoc, ← sub_div, ← he, div_right_comm (directions k)]
  exact ⟨div_nonneg hpos (endpoint_den_pos hβ hs).le,
    div_le_div_of_nonneg_right hle (endpoint_den_pos hβ hs).le⟩


theorem cutoff_gap (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β)) (hR : 0 < R)
    (he : |conditionedEndpoint β (clipSquare i R) -
      unrestrictedEndpoint β (clipSquare i R)| ≤ η) :
    |secondDefect i β| ≤ R * η + unrestrictedEndpoint β (coordinatePower i 16) / R^7 / q β := by
  have hq := q_pos hβ hs
  let M := unrestrictedEndpoint β (coordinatePower i 16) / R^7
  have h1 : 0 ≤ endpointAvg β (coordinatePower i 2) - R * endpointAvg β (clipSquare i R) ∧
      endpointAvg β (coordinatePower i 2) - R * endpointAvg β (clipSquare i R) ≤ M :=
    clip_avg i hβ hs hR (J_nonneg hβ) (J_majorant hβ le_rfl)
  have h2 : 0 ≤ unrestrictedEndpoint β (coordinatePower i 2) -
      R * unrestrictedEndpoint β (clipSquare i R) ∧
      unrestrictedEndpoint β (coordinatePower i 2) - R * unrestrictedEndpoint β (clipSquare i R) ≤ M :=
    clip_avg i hβ hs hR (majorant_nonneg (G_nonneg hβ)) (fun _ _ _ _ => le_rfl)
  have h3 : 0 ≤ conditionedEndpoint β (coordinatePower i 2) -
      R * conditionedEndpoint β (clipSquare i R) ∧
      conditionedEndpoint β (coordinatePower i 2) - R * conditionedEndpoint β (clipSquare i R)
        ≤ M / q β := by
    rw [conditionedEndpoint, conditionedEndpoint, ← mul_div_assoc, ← sub_div]
    exact ⟨div_nonneg h1.1 hq.le, div_le_div_of_nonneg_right h1.2 hq.le⟩
  have h4 : M ≤ M / q β := (le_div_iff₀ hq).mpr
    (mul_le_of_le_one_right (h2.1.trans h2.2) (q_le_one hβ hs))
  have h5 := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hR.le
  have h6 := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hR.le
  unfold secondDefect
  change _ ≤ R * η + M / q β
  exact abs_le.mpr ⟨by linarith only [h3.1,h2.2,h4,h6],
    by linarith only [h3.2,h2.1,h5]⟩

def height (i : Fin 4) (β : ℝ) := m2 i β + 1 / 4

def level (i : Fin 4) (t : ℝ) := height i (betaC-t) * T t ^ ((3:ℝ)/8)

theorem height_pos (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) : 0 < height i β :=
  add_pos (m2_pos hβ hs i) (by norm_num)

theorem tail_cost {m H t x L : ℝ} (hm : 0 < m) (hH : 0 ≤ H) (ht : 1 ≤ t)
    (hx : 0 < x) (hL : 1 ≤ L * t * x) :
    H * m ^ 8 / (m * t ^ ((3:ℝ)/8)) ^ 7 / x ≤
      L * H * m * t ^ (-(3:ℝ)/2) := by
  have ht0 := zero_lt_one.trans_le ht
  have hL0 : 0 ≤ L := by
    by_contra! h
    exact (not_lt_of_ge (zero_le_one.trans hL))
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h ht0) hx)
  have hpow : t ^ (-(13:ℝ)/8) ≤ t ^ (-(3:ℝ)/2) :=
    Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  calc
    _ ≤ H * m ^ 8 / (m * t ^ ((3:ℝ)/8)) ^ 7 * (L*t) := by
      rw [div_eq_mul_inv _ x]
      exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ hx).mpr hL) (by positivity)
    _ = L * H * m * t ^ (-(13:ℝ)/8) := by
      rw [mul_pow, ← Real.rpow_mul_natCast ht0.le, neg_div, Real.rpow_neg ht0.le]
      have h7 : t ^ ((3:ℝ)/8 * (↑(7:ℕ) : ℝ)) = t * t ^ ((13:ℝ)/8) := by
        rw [show ((3:ℝ)/8 * (↑(7:ℕ) : ℝ)) = 1 + (13:ℝ)/8 by norm_num,
          Real.rpow_add ht0, Real.rpow_one]
      rw [h7]
      have hpos := Real.rpow_pos_of_pos ht0 ((13:ℝ)/8)
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- A pointwise cutoff bound. H is the unrestricted sixteenth-moment
constant, E the error constant for the clipped test and L bounds 1/(qT). -/
theorem clipped_to_defect (i : Fin 4) {E H L t : ℝ}
    (ht : 0 < t) (hc : t < betaC) (hT : 1 ≤ T t) (hH : 0 ≤ H)
    (hL : 1 ≤ L * T t * q (betaC-t))
    (h16 : unrestrictedEndpoint (betaC-t) (coordinatePower i 16) ≤ H * height i (betaC-t)^8)
    (he : |conditionedEndpoint (betaC-t) (clipSquare i (level i t)) -
      unrestrictedEndpoint (betaC-t) (clipSquare i (level i t))| ≤ E * T t ^ (-(15:ℝ)/8)) :
    |normalizedDefect i (betaC-t)| ≤ (E + L * H) * T t ^ (-(3:ℝ)/2) := by
  have hb := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hb.le (sub_lt_self _ ht)
  have hq := q_pos hb.le hs
  have hm := height_pos i hb hs
  have ht0 := zero_lt_one.trans_le hT
  have hr : 0 < level i t := mul_pos hm (Real.rpow_pos_of_pos ht0 _)
  change |secondDefect i (betaC-t) / height i (betaC-t)| ≤ _
  rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
  refine (cutoff_gap i hb.le hs hr he).trans ?_
  have htail := tail_cost hm hH hT hq hL
  have heq : level i t * (E * T t ^ (-(15:ℝ)/8)) =
      E * height i (betaC-t) * T t ^ (-(3:ℝ)/2) := by
    rw [level, mul_mul_mul_comm, ← Real.rpow_add ht0,
      show (3:ℝ)/8 + -(15:ℝ)/8 = -(3:ℝ)/2 by norm_num, mul_comm (height _ _)]
  rw [heq]
  refine le_trans (add_le_add le_rfl
    ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h16 (pow_pos hr _).le) hq.le).trans
      htail)) ?_
  exact le_of_eq (by ring)

theorem inverse_q {t A : ℝ} (ht : 0 < t) (hc : t < betaC)
    (hB : t * B t ≤ 1/16) (hu : B t ≤ A * T t) :
    1 ≤ (16 * betaC * A) * T t * q (betaC-t) := by
  have hb := sub_nonneg.mpr hc.le
  have hs := summable_of_lt_betaC hb (sub_lt_self _ ht)
  have hχ := chi_pos hb hs
  have hq := q_nonneg hb
  have hn : 0 ≤ B t := tsum_nonneg fun _ => sq_nonneg _
  have hi := (one_div_le (by positivity : 0 < 8*t) hχ).mp (chi_lower ht hc)
  rw [one_div] at hi
  have hag : 1 ≤ B t / chi (betaC-t) + 8 * (betaC-t) * B t * q (betaC-t) :=
    (ag_bound hb hs).1.trans (ag_bound hb hs).2
  rw [div_eq_mul_inv] at hag
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul (sub_le_self betaC ht.le) hu hn critical_point_bounds.1.le) hq
  linarith only [hag, hB, hmul, mul_le_mul_of_nonneg_left hi hn]

theorem rough_of_upper {A : ℝ} (h : ∀ᶠ t in 𝓝[>] 0, B t ≤ A * T t) :
    ∀ᶠ t in 𝓝[>] 0, t * B t ≤ 1/16 := by
  have h0 : Tendsto (fun t => A * (t * T t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using gap_mul_T.const_mul A
  filter_upwards [eventually_mem_nhdsWithin,h,h0.eventually_lt_const
    (show (0 : ℝ) < 1/16 by norm_num)] with t ht hB h1
  exact (mul_le_mul_of_nonneg_left hB (le_of_lt ht)).trans
    (by rw [mul_left_comm]; exact h1.le)


theorem three_sixteenth (x y z : ℝ) (hz : |z| ≤ 1) :
    (x-y-z)^16 ≤ 3^16 * (x^16 + y^16 + 1) := by
  let M := max (max |x| |y|) (1:ℝ)
  have hx : |x| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hy : |y| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h1 : 1 ≤ M := le_max_right _ _
  have h : |x-y-z| ≤ 3 * M := by
    linarith only [abs_sub (x-y) z, abs_sub x y, hx,hy,h1,hz]
  have hm : M^16 ≤ x^16 + y^16 + 1 := by
    have hx0 : 0 ≤ x^16 := by positivity
    have hy0 : 0 ≤ y^16 := by positivity
    rcases le_total (max |x| |y|) (1:ℝ) with h'|h'
    · rw [show M = 1 from max_eq_right h', one_pow]
      exact le_add_of_nonneg_left (add_nonneg hx0 hy0)
    · rw [show M = max |x| |y| from max_eq_left h']
      rcases le_total |x| |y| with he|he
      · rw [max_eq_right he, ← abs_pow, abs_of_nonneg hy0]
        linarith only [hx0]
      · rw [max_eq_left he, ← abs_pow, abs_of_nonneg hx0]
        linarith only [hy0]
  have hle := pow_le_pow_left₀ (abs_nonneg _) h 16
  rw [← abs_pow,abs_of_nonneg (show 0 ≤ (x-y-z)^16 by positivity), mul_pow] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hm (by positivity))

theorem mass_sixteen (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β))
    (e : Site) (he : |(e i : ℝ)| ≤ 1) :
    testMass (majorant (G β)) (coordinatePower i 16) e ≤
      3^16 * (2 * axialMoment i 16 β * chi β + (chi β)^2) := by
  let H := fun x => coordinatePower i 16 x * G β x
  have hn (x : Site) : 0 ≤ H x := mul_nonneg (by unfold coordinatePower; positivity) (G_nonneg hβ _)
  have h16 : Summable H := axialMoment_summable hβ hs i 16
  have hl := h16.mul_of_nonneg hs hn (G_nonneg hβ)
  have hr := hs.mul_of_nonneg h16 (G_nonneg hβ) hn
  have hg := hs.mul_of_nonneg hs (G_nonneg hβ) (G_nonneg hβ)
  have ha := (hl.add hr).add hg
  let r := Equiv.prodCongr (Equiv.refl Site) (Equiv.addRight e)
  have hsum := r.summable_iff.mpr
    (endpoint_polynomial_summable hβ hs zero_le_one (coordinatePower_bound i 16) e)
  rw [testMass, ← r.tsum_eq]
  refine le_trans (hsum.tsum_le_tsum ?_ (ha.mul_left ((3:ℝ)^16))) ?_
  · rintro ⟨x,y⟩
    have h := mul_le_mul_of_nonneg_right (three_sixteenth (x i) (y i) (e i) he)
      (mul_nonneg (G_nonneg hβ x) (G_nonneg hβ y))
    change coordinatePower i 16 (x-(y+e)) * (G β (x-0) * G β (y+e-e)) ≤
      3^16 * (H x * G β y + G β x * H y + G β x * G β y)
    simp only [sub_zero, add_sub_cancel_right, H, coordinatePower, Pi.sub_apply, Pi.add_apply,
      Int.cast_sub, Int.cast_add, ← sub_sub]
    exact h.trans_eq (by ring)
  · rw [tsum_mul_left, (hl.add hr).tsum_add hg, hl.tsum_add hr,
      ← h16.tsum_mul_tsum hs hl, ← hs.tsum_mul_tsum h16 hr, ← hs.tsum_mul_tsum hs hg]
    change 3^16 * (axialMoment i 16 β * chi β + chi β * axialMoment i 16 β + chi β * chi β)
      ≤ _
    exact le_of_eq (by ring)

theorem unrestricted_sixteen (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β)) :
    unrestrictedEndpoint β (coordinatePower i 16) ≤
      3^16 * (2 * (axialMoment i 16 β / chi β) + 1) := by
  have hc := chi_pos hβ hs
  have h (j : Fin 4) : |(step j i : ℝ)| ≤ 1 := by unfold step; split <;> simp
  have h' (j : Fin 4) : |((-step j) i : ℝ)| ≤ 1 := by simpa using h j
  let M := 3^16 * (2 * axialMoment i 16 β * chi β + (chi β)^2)
  have hsum : directions (testMass (majorant (G β)) (coordinatePower i 16)) ≤ 8*M := by
    rw [← directions_const]
    exact sum_le_sum fun j _ => add_le_add
      (mass_sixteen i hβ hs _ (h j)) (mass_sixteen i hβ hs _ (h' j))
  rw [unrestrictedEndpoint, div_le_iff₀ (endpoint_den_pos hβ hs)]
  refine hsum.trans_eq ?_
  unfold M
  field_simp
  ring


theorem unrestricted_scaled (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    {M : ℝ} (hM : 0 ≤ M) (h16 : axialMoment i 16 β / chi β ≤ M * (m2 i β)^8) :
    unrestrictedEndpoint β (coordinatePower i 16) ≤
      (3^16 * (2*M + 4^8)) * height i β ^ 8 := by
  have h0 := m2_pos hβ hs i
  have hm : (m2 i β)^8 ≤ height i β ^ 8 :=
    pow_le_pow_left₀ h0.le (le_add_of_nonneg_right (by norm_num)) _
  have h1 : 1 ≤ (4:ℝ)^8 * height i β ^ 8 := by
    rw [← mul_pow]
    exact one_le_pow₀ (by unfold height; linarith only [h0])
  refine (unrestricted_sixteen i hβ.le hs).trans ?_
  rw [mul_assoc ((3:ℝ)^16), add_mul, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (h16.trans (mul_le_mul_of_nonneg_left hm hM)) (by norm_num)) h1) (by positivity)

/-- The separation estimate needed by this argument concerns only
one bounded test at each temperature, under the eight-direction average. -/
def ClippedEstimate (i : Fin 4) (E : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, |conditionedEndpoint (betaC-t) (clipSquare i (level i t)) -
    unrestrictedEndpoint (betaC-t) (clipSquare i (level i t))| ≤ E * T t ^ (-(15:ℝ)/8)

theorem clipped_of_bounded (i : Fin 4) {E : ℝ}
    (h : ∀ᶠ t in 𝓝[>] 0, ∀ φ : Site → ℝ, (∀ x, |φ x| ≤ 1) →
      |endpointAvg (betaC-t) φ - q (betaC-t) * unrestrictedEndpoint (betaC-t) φ| ≤
        q (betaC-t) * (E * T t ^ (-(15:ℝ)/8))) : ClippedEstimate i E := by
  filter_upwards [eventual_logSize_lower ordered_nonempty,h] with t ht he
  obtain ⟨ht,hc,hT,_⟩ := ht
  have hβ := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hβ.le (sub_lt_self _ ht)
  have hq := q_pos hβ.le hs
  have hR : 0 < level i t :=
    mul_pos (height_pos i hβ hs) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) _)
  have h1 := he _ (clipSquare_bound i hR)
  let φ := clipSquare i (level i t)
  have hid : conditionedEndpoint (betaC-t) φ - unrestrictedEndpoint (betaC-t) φ =
      (endpointAvg (betaC-t) φ - q (betaC-t) * unrestrictedEndpoint (betaC-t) φ) /
        q (betaC-t) := by
    rw [conditionedEndpoint,sub_div,mul_div_cancel_left₀ _ hq.ne']
  rw [hid,abs_div,abs_of_pos hq,div_le_iff₀ hq,mul_comm _ (q (betaC-t))]
  exact h1

/-- A spin bubble upper bound, one axial moment and the clipped test
suffice. No limiting susceptibility or spatial amplitude is assumed. -/
theorem spatialD_of_clip (i : Fin 4) {A M E : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hB : ∀ᶠ t in 𝓝[>] 0, B t ≤ A * T t)
    (h16 : ∀ᶠ t in 𝓝[>] 0, axialMoment i 16 (betaC-t) / chi (betaC-t) ≤ M * (m2 i (betaC-t))^8)
    (he : ClippedEstimate i E) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) := by
  have hr := rough_of_upper hB
  have hC := critical_point_bounds.1
  apply spatialD_of_endpoint i
    (by positivity : 0 ≤ E + (16 * betaC * A) * (3^16 * (2*M + 4^8))) hr
  filter_upwards [eventual_logSize_lower ordered_nonempty,hB,hr,h16,he]
    with t ht hB' hr' hm h
  obtain ⟨ht,hc,hT,_⟩ := ht
  have hb := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hb.le (sub_lt_self _ ht)
  exact clipped_to_defect i ht hc hT (by positivity) (inverse_q ht hc hr' hB')
    (unrestricted_scaled i hb hs hM hm) h

end
end IsingLattice.Endpoint
