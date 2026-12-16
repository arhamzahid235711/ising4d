import Ising4D.formal.MomentProduct

/-!
# Reducing the unbounded endpoint test to inner observations

Two positive terminal weights suffice. The first is proportional to
the sixteenth power of its own displacement and has mass one. The
second has mass at most 27/20 and grows quadratically. Exchanging the
roots and recentering reduces the comparison to one order, evaluated
in all eight directions. This argument uses no uniform high-moment
bounds and does not multiply a TV error by an unbounded test.
-/

namespace IsingLattice.Endpoint
noncomputable section
open Filter Finset Thermal
open scoped Topology

variable {β : ℝ}

def heavy (i : Fin 4) (β : ℝ) (x : Site) : ℝ :=
  coordinatePower i 16 x / axialMoment i 16 β

def light (i : Fin 4) (β : ℝ) (x : Site) : ℝ :=
  (5/4 + (1/(10*height i β))*coordinatePower i 2 x) / chi β

def mixedRow (i : Fin 4) (β : ℝ) (e : Site) (p : Site × Site) : ℝ :=
  heavy i β p.1 * light i β (p.2-e) * J β 0 p.1 e p.2

def mixedMass (i : Fin 4) (β : ℝ) (e : Site) : ℝ :=
  ∑' p, mixedRow i β e p

theorem axialMoment16_pos (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) :
    0 < axialMoment i 16 β := by
  refine (axialMoment_summable hβ.le hs i 16).tsum_pos
    (fun _ => mul_nonneg (by unfold coordinatePower; positivity) (G_nonneg hβ.le _)) (step i) ?_
  simpa [coordinatePower] using G_step_pos hβ i

theorem heavy_nonneg (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) (x : Site) :
    0 ≤ heavy i β x :=
  div_nonneg (by unfold coordinatePower; positivity) (axialMoment16_pos i hβ hs).le

theorem light_nonneg (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) (x : Site) :
    0 ≤ light i β x := by
  have hh := height_pos i hβ hs
  have hc := chi_pos hβ.le hs
  unfold light coordinatePower
  positivity

theorem heavy_mass (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) :
    HasSum (fun x => heavy i β x * G β x) 1 := by
  have h := (axialMoment_summable hβ.le hs i 16).hasSum.div_const (axialMoment i 16 β)
  change HasSum _ (axialMoment i 16 β / axialMoment i 16 β) at h
  rw [div_self (axialMoment16_pos i hβ hs).ne'] at h
  exact h.congr_fun fun x => by dsimp [heavy]; ring

theorem light_mass (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) :
    HasSum (fun x => light i β x * G β x) (5/4 + (1/(10*height i β))*m2 i β) := by
  have h := ((hs.hasSum.mul_left (5/4)).add
    ((axialMoment_summable hβ.le hs i 2).hasSum.mul_left (1/(10*height i β)))).div_const (chi β)
  change HasSum _ ((5/4*chi β + 1/(10*height i β)*axialMoment i 2 β)/chi β) at h
  have hc := chi_pos hβ.le hs
  convert h using 1
  · funext x
    dsimp [light]
    ring
  · rw [add_div,mul_div_cancel_right₀ _ hc.ne',mul_div_assoc]
    rfl

theorem light_mass_bound (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) :
    ∑' x, light i β x * G β x ≤ 27/20 := by
  rw [(light_mass i hβ hs).tsum_eq]
  have hh := height_pos i hβ hs
  have h : m2 i β ≤ height i β := le_add_of_nonneg_right (by norm_num)
  have h' : 1/(10*height i β) * m2 i β ≤ 1/10 := by
    rw [one_div, ←div_eq_inv_mul,div_le_iff₀ (by positivity : 0 < 10*height i β)]
    linarith only [h]
  linarith only [h']

theorem mixed_majorant (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) (e : Site) :
    Summable (fun p : Site × Site =>
      heavy i β p.1 * light i β (p.2-e) * (G β p.1 * G β (p.2-e))) := by
  let r := Equiv.prodCongr (Equiv.refl Site) (Equiv.addRight e)
  apply r.summable_iff.mp
  have h := (heavy_mass i hβ hs).summable.mul_of_nonneg
    (light_mass i hβ hs).summable
    (fun x => mul_nonneg (heavy_nonneg i hβ hs x) (G_nonneg hβ.le _))
    (fun x => mul_nonneg (light_nonneg i hβ hs x) (G_nonneg hβ.le _))
  refine h.congr fun ⟨x,y⟩ => ?_
  change heavy i β x * G β x * (light i β y * G β y) =
    heavy i β x * light i β (y+e-e) * (G β x * G β (y+e-e))
  rw [add_sub_cancel_right]
  ring

theorem mixed_sum (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) (e : Site) :
    HasSum (mixedRow i β e) (mixedMass i β e) := by
  apply Summable.hasSum
  have hw (p : Site × Site) := mul_nonneg (heavy_nonneg i hβ hs p.1) (light_nonneg i hβ hs (p.2-e))
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (hw p)
    (J_nonneg hβ.le _ _ _ _)) ?_ (mixed_majorant i hβ hs e)
  intro p
  apply mul_le_mul_of_nonneg_left _ (hw p)
  simpa only [sub_zero] using J_le hβ.le 0 p.1 e p.2

theorem mixed_swapped (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) (e : Site) :
    HasSum (fun p : Site × Site =>
      heavy i β (p.2-e) * light i β p.1 * J β 0 p.1 e p.2) (mixedMass i β (-e)) := by
  let r := (Equiv.prodComm Site Site).trans
    (Equiv.prodCongr (Equiv.subRight e) (Equiv.subRight e))
  refine (r.hasSum_iff.mpr (mixed_sum i hβ hs (-e))).congr_fun ?_
  rintro ⟨x,y⟩
  symm
  change heavy i β (y-e) * light i β (x-e- -e) * J β 0 (y-e) (-e) (x-e) =
    heavy i β (y-e) * light i β x * J β 0 x e y
  rw [sub_neg_eq_add,sub_add_cancel,J_exchange β 0 x e y,J_recenter hβ.le e y 0 x,zero_sub]

theorem split_power16 (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    (e : Site) (he : |(e i : ℝ)| ≤ 1) (x y : Site) :
    coordinatePower i 16 (x-y) ≤
      axialMoment i 16 β * chi β *
        (heavy i β x * light i β (y-e) + heavy i β (y-e) * light i β x) +
        productConst * height i β ^ 8 := by
  have hh : 1/4 ≤ height i β := le_add_of_nonneg_left (m2_pos hβ hs i).le
  have h := paired_power16 (x i) ((y-e) i) (e i) (height i β) he hh
  have ha : ((x i : ℝ) - ((y-e) i : ℝ) - (e i : ℝ)) = ((x-y) i : ℝ) := by
    simp only [Pi.sub_apply,Int.cast_sub]
    ring
  rw [ha] at h
  refine h.trans_eq (congrArg (· + productConst * height i β ^ 8) ?_)
  have hM := axialMoment16_pos i hβ hs
  have hc := chi_pos hβ.le hs
  have hh' := height_pos i hβ hs
  unfold heavy light coordinatePower
  field_simp
  ring

theorem mixed_controls_mass (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    (e : Site) (he : |(e i : ℝ)| ≤ 1) :
    testMass (J β) (coordinatePower i 16) e ≤
      axialMoment i 16 β * chi β * (mixedMass i β e + mixedMass i β (-e)) +
      productConst * height i β ^ 8 * testMass (J β) (fun _ => 1) e := by
  have hm := ((mixed_sum i hβ hs e).add (mixed_swapped i hβ hs e)).mul_left
    (axialMoment i 16 β * chi β)
  have he' := (J_one_summable hβ.le hs e).hasSum.mul_left (productConst * height i β ^ 8)
  have ht := tested_summable (J_nonneg hβ.le) (J_majorant hβ.le le_rfl)
    (endpoint_polynomial_summable hβ.le hs zero_le_one (coordinatePower_bound i 16)) e
  refine hasSum_le ?_ ht.hasSum (hm.add he')
  rintro ⟨x,y⟩
  have h := mul_le_mul_of_nonneg_right (split_power16 i hβ hs e he x y) (J_nonneg hβ.le 0 x e y)
  simp only [tested,mixedRow,one_mul]
  exact h.trans_eq (by ring)

theorem mixed_controls_end (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    (hm : ∀ e, l1 e = 1 → mixedMass i β e ≤ 3/2 * q β) :
    end16 i β ≤ 3 * m16 i β + productConst * height i β ^ 8 := by
  have hc := chi_pos hβ.le hs
  have hq := q_pos hβ.le hs
  have hM := axialMoment16_pos i hβ hs
  let U := (3 * m16 i β + productConst * height i β ^ 8) * q β * (chi β)^2
  have hu (e : Site) (he : l1 e = 1) : testMass (J β) (coordinatePower i 16) e ≤ U := by
    have hn : l1 (-e) = 1 := by simpa using he
    have h1 : |(e i : ℝ)| ≤ 1 := by
      obtain ⟨j,rfl|rfl⟩ := (l1_one e).mp he <;> simp [step] <;> split <;> simp
    have heq := (eq_div_iff (sq_pos_of_pos hc).ne').mp (q_fixed hβ.le hs e he)
    have hpair : mixedMass i β e + mixedMass i β (-e) ≤ 3 * q β := by
      linarith only [hm e he,hm _ hn]
    refine (mixed_controls_mass i hβ hs _ h1).trans ?_
    rw [←heq]
    refine (add_le_add (mul_le_mul_of_nonneg_left hpair
      (by positivity : 0 ≤ axialMoment i 16 β * chi β)) le_rfl).trans_eq ?_
    unfold U m16
    field_simp
    ring
  have ht : directions (testMass (J β) (coordinatePower i 16)) ≤ 8*U := by
    rw [←directions_const]
    exact sum_le_sum fun j _ => add_le_add (hu _ (l1_step j))
      (hu _ ((l1_one _).mpr ⟨j,Or.inr rfl⟩))
  rw [end16,conditionedEndpoint,endpointAvg,div_le_iff₀ hq,div_le_iff₀ (endpoint_den_pos hβ.le hs)]
  exact ht.trans_eq (by unfold U; ring)

def MixedComparison (i : Fin 4) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, ∀ e, l1 e = 1 → mixedMass i (betaC-t) e ≤ 3/2 * q (betaC-t)

theorem mixed_upper (i : Fin 4) (hm : MixedComparison i) :
    UpperAtThreshold i (productConst + 1) := by
  filter_upwards [eventual_logSize_lower ordered_nonempty,hm] with t ht h hlarge
  obtain ⟨ht,hc,_⟩ := ht
  have hb := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hb.le (sub_lt_self _ ht)
  have h0 := pow_nonneg (height_pos i hb hs).le 8
  linarith only [hlarge,h0,mixed_controls_end i hb hs h]

theorem spatialD_of_mixed (i : Fin 4) {A E : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hB : ∀ᶠ t in 𝓝[>] 0, B t ≤ A * T t)
    (hm : MixedComparison i) (he : ClippedEstimate i E) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) :=
  spatialD_of_upper i hA (add_pos_of_nonneg_of_pos productConst_nonneg zero_lt_one) hE hB
    (mixed_upper i hm) he

end
end IsingLattice.Endpoint
