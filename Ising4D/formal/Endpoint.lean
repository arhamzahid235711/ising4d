import Ising4D.formal.Ordered

/-!
# Retaining the endpoint difference in an encounter

A finite graph can be embedded in any additive commutative group. Its
vertices need not be closed under translation. The comparison probability
on the group is allowed to have infinite support. For a nonnegative test
the omitted translated endpoints can be added in the upper bound. A
separate lower estimate for the total mass is needed for signed tests.

The finite contact decomposition and the bound on its individual weights
are exact. The final comparison has explicit error inputs on those weights
and the total encounter mass. No decay estimate is postulated by a
definition of the model.
-/

namespace IsingCurrent.Endpoint

open Finset Ordered
open scoped Classical
noncomputable section

section Reference

variable {Γ V : Type*} [AddCommGroup Γ]

/-- Difference of two independent displacements of law π. -/
def reference (π f : Γ → ℝ) : ℝ :=
  ∑' p : Γ × Γ, π p.1 * π p.2 * f (p.1 - p.2)

theorem reference_summable {π f : Γ → ℝ} (hπ : HasSum π 1)
    {K : ℝ} (hf : ∀ v, |f v| ≤ K) :
    Summable (fun p : Γ × Γ => π p.1 * π p.2 * f (p.1 - p.2)) := by
  have h := (hasSum_real_mul hπ hπ).summable
  apply Summable.of_norm_bounded _ ((summable_real_norm h).mul_right K)
  intro p
  rw [norm_mul, Real.norm_eq_abs (f _)]
  exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)

theorem reference_one {π : Γ → ℝ} (hπ : HasSum π 1) :
    reference π (fun _ => 1) = 1 := by
  have h := hasSum_real_mul hπ hπ
  simpa [reference] using h.tsum_eq

theorem reference_add_one {π f : Γ → ℝ} (hπ : HasSum π 1) (hf : ∀ v, |f v| ≤ 1) :
    reference π (fun v => 1 + f v) = 1 + reference π f := by
  have hs := reference_summable hπ (f := fun _ => 1) (K := 1) (fun _ => le_of_eq abs_one)
  have h := hs.tsum_add (reference_summable hπ hf)
  unfold reference
  simp only [mul_add, h]
  exact congrArg (· + reference π f) (reference_one hπ)

theorem reference_neg (π f : Γ → ℝ) :
    reference π (fun v => -f v) = -reference π f := by
  simp only [reference, mul_neg, tsum_neg]

/-- Restrict two translated independent endpoints to the graph.
No factor depending on the translation is left in the test. -/
theorem common_shift [Fintype V] (ι : V ↪ Γ) (z : V) {π f : Γ → ℝ}
    (hπ : HasSum π 1) (hp : ∀ v, 0 ≤ π v) {K : ℝ}
    (h0 : ∀ v, 0 ≤ f v) (hf : ∀ v, f v ≤ K) :
    (∑ x, ∑ y, π (ι x - ι z) * π (ι y - ι z) * f (ι x - ι y)) ≤ reference π f := by
  let shift : V ↪ Γ := ⟨fun x => ι x - ι z,
    fun _ _ h => ι.injective (sub_left_inj.mp h)⟩
  have hs := reference_summable hπ (f := f) (K := K)
    (fun v => (abs_of_nonneg (h0 v)).trans_le (hf v))
  have h := hs.sum_le_tsum (univ.map (shift.prodMap shift))
    (fun p _ => mul_nonneg (mul_nonneg (hp _) (hp _)) (h0 _))
  rw [sum_map, Fintype.sum_prod_type] at h
  simpa [shift, Function.Embedding.coe_prodMap, sub_sub_sub_cancel_right, reference] using h

variable [Fintype V]

def joint (ι : V ↪ Γ) (Q : V → V → V → ℝ) (f : Γ → ℝ) : ℝ :=
  ∑ z, ∑ x, ∑ y, Q z x y * f (ι x - ι y)

/-- The sum of positive errors is taken before pushing the endpoint pair
to its difference or summing out the common site. -/
def excess (ι : V ↪ Γ) (Q : V → V → V → ℝ) (R : V → ℝ) (π : Γ → ℝ) : ℝ :=
  ∑ z, ∑ x, ∑ y, max (Q z x y - R z * (π (ι x - ι z) * π (ι y - ι z))) 0

omit [Fintype V] [AddCommGroup Γ] in
private theorem one_term {f K : ℝ} (a b : ℝ) (h0 : 0 ≤ f) (hf : f ≤ K) :
    a * f ≤ b * f + K * max (a - b) 0 := by
  have h := mul_le_mul (le_max_left (a-b) 0) hf h0 (le_max_right _ _)
  linarith

theorem upper (ι : V ↪ Γ) (Q : V → V → V → ℝ) {R : V → ℝ} {π f : Γ → ℝ}
    (hr : ∀ z, 0 ≤ R z) (hπ : HasSum π 1) (hp : ∀ v, 0 ≤ π v) {K : ℝ}
    (h0 : ∀ v, 0 ≤ f v) (hf : ∀ v, f v ≤ K) :
    joint ι Q f ≤ (∑ z, R z) * reference π f + K * excess ι Q R π := by
  calc
    _ ≤ ∑ z, ∑ x, ∑ y, ((R z * (π (ι x - ι z) * π (ι y - ι z))) * f (ι x - ι y) +
        K * max (Q z x y - R z * (π (ι x - ι z) * π (ι y - ι z))) 0) := by
      exact sum_le_sum fun z _ => sum_le_sum fun x _ => sum_le_sum fun y _ =>
        one_term _ _ (h0 _) (hf _)
    _ = (∑ z, R z * ∑ x, ∑ y, π (ι x - ι z) * π (ι y - ι z) * f (ι x - ι y)) +
        K * excess ι Q R π := by
      simp only [sum_add_distrib, excess, mul_sum, mul_assoc]
    _ ≤ _ := by
      rw [sum_mul]
      exact add_le_add_right (sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (common_shift ι z hπ hp h0 hf) (hr z)) _

theorem joint_add_one (ι : V ↪ Γ) (Q : V → V → V → ℝ) (f : Γ → ℝ) :
    joint ι Q (fun v => 1 + f v) = joint ι Q (fun _ => 1) + joint ι Q f := by
  simp only [joint, mul_add, sum_add_distrib]

theorem joint_neg (ι : V ↪ Γ) (Q : V → V → V → ℝ) (f : Γ → ℝ) :
    joint ι Q (fun v => -f v) = -joint ι Q f := by
  simp only [joint, mul_neg, sum_neg_distrib]

/-- A one-sided comparison and a scalar lower bound suffice for all
signed tests of the difference. No pointwise lower bound is used. -/
theorem variation (ι : V ↪ Γ) (Q : V → V → V → ℝ) {R : V → ℝ} {π : Γ → ℝ}
    (hr : ∀ z, 0 ≤ R z) (hπ : HasSum π 1) (hp : ∀ v, 0 ≤ π v)
    {ε δ : ℝ} (he : excess ι Q R π ≤ ε)
    (hl : (∑ z, R z) - joint ι Q (fun _ => 1) ≤ δ)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |joint ι Q f - (∑ z, R z) * reference π f| ≤ 2 * ε + δ := by
  have one (g : Γ → ℝ) (hg : ∀ v, |g v| ≤ 1) :
      joint ι Q g - (∑ z, R z) * reference π g ≤ 2 * ε + δ := by
    have h := upper ι Q (f := fun v => 1 + g v) hr hπ hp (K := 2)
      (fun v => by dsimp; linarith [(abs_le.mp (hg v)).1])
      (fun v => by dsimp; linarith [(abs_le.mp (hg v)).2])
    rw [joint_add_one, reference_add_one hπ hg] at h
    linarith only [h, he, hl]
  have hm := one (fun v => -f v) (fun v => by simpa using hf v)
  rw [joint_neg, reference_neg] at hm
  exact abs_le.mpr ⟨by linarith only [hm], one f hf⟩

end Reference

section Current

variable {E V Γ : Type*} [Fintype E] [Fintype V] [LinearOrder V] [AddCommGroup Γ]
variable (G : Bonds E V) (J : E → ℝ)

/-- Mass billed at z with both actual terminals held fixed. The weight
w equals the reciprocal full susceptibility in the application. -/
def contact (w : ℝ) (a b z x y : V) : ℝ :=
  w ^ 2 * ∑ P : Set V,
    eventMass G J (pair z a) (pair z x) (fun N => cluster G N z = P) *
    charge (fun S => remaining G J S b y) P.toFinset z

/-- Upper bound without a normalised contact price. This quantity can
vanish, including for disconnected graphs or zero couplings. -/
def fourLegs (w : ℝ) (a b z x y : V) : ℝ :=
  w ^ 2 * (correlation G J (pair z a) * correlation G J (pair z x) *
    (correlation G J (pair b z) * correlation G J (pair z y)))

def pole (price : ℝ) (a b z : V) : ℝ :=
  price * (correlation G J (pair z a) * correlation G J (pair b z))

def tested (ι : V ↪ Γ) (w : ℝ) (a b : V) (f : Γ → ℝ) : ℝ :=
  ∑ x, ∑ y, w ^ 2 * interaction G J a x b y * f (ι x - ι y)

theorem contact_bounds (w : ℝ) (a b z x y : V) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ contact G J w a b z x y ∧
    contact G J w a b z x y ≤ fourLegs G J w a b z x y := by
  have htotal : ∑ P : Set V,
      eventMass G J (pair z a) (pair z x) (fun N => cluster G N z = P) =
        correlation G J (pair z a) * correlation G J (pair z x) := by
    simpa only [and_true, eventMass_true] using
      (eventMass_by_cluster G J (pair z a) (pair z x) z (fun _ => True)).symm
  constructor
  · exact mul_nonneg (sq_nonneg _) (sum_nonneg fun P _ =>
      mul_nonneg (eventMass_nonneg G J _ _ _ hJ)
        (current_contact_bounds G J b y z P.toFinset hJ).1)
  · unfold contact fourLegs
    rw [← htotal, sum_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun P _ =>
      mul_le_mul_of_nonneg_left (current_contact_bounds G J b y z P.toFinset hJ).2
        (eventMass_nonneg G J _ _ _ hJ)) (sq_nonneg _)

theorem sum_contact (w : ℝ) (a b x y : V) (hJ : ∀ e, 0 ≤ J e) :
    ∑ z, contact G J w a b z x y = w ^ 2 * interaction G J a x b y := by
  rw [current_contact G J a x b y hJ, mul_sum]
  rfl

theorem joint_contact (ι : V ↪ Γ) (w : ℝ) (a b : V) (hJ : ∀ e, 0 ≤ J e) (f : Γ → ℝ) :
    joint ι (contact G J w a b) f = tested G J ι w a b f := by
  unfold joint tested
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul, sum_contact G J w a b x y hJ]

omit [Fintype V] in
theorem pole_nonneg {price : ℝ} (a b z : V) (hJ : ∀ e, 0 ≤ J e) (hc : 0 ≤ price) :
    0 ≤ pole G J price a b z :=
  mul_nonneg hc (mul_nonneg (correlation_nonneg G J _ hJ) (correlation_nonneg G J _ hJ))

omit [Fintype V] in
/-- On finite free boxes only domination by the unrestricted terminal
kernel is required. No row is renormalised after restricting the box. -/
theorem legs_le (ι : V ↪ Γ) {w price : ℝ} (a b z x y : V)
    (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w) (hc : 0 ≤ price)
    {π : Γ → ℝ} (hleg : ∀ s t, w * correlation G J (pair s t) ≤ π (ι t - ι s)) :
    price * fourLegs G J w a b z x y ≤
      pole G J price a b z * (π (ι x - ι z) * π (ι y - ι z)) := by
  have hn (s t) : 0 ≤ w * correlation G J (pair s t) :=
    mul_nonneg hw (correlation_nonneg G J _ hJ)
  calc
    _ = pole G J price a b z *
        (w * correlation G J (pair z x) * (w * correlation G J (pair z y))) := by
      unfold pole fourLegs
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (hleg z x) (hleg z y) (hn z y) ((hn z x).trans (hleg z x)))
      (pole_nonneg G J a b z hJ hc)

/-- The weak estimate on bad labels pays the entire four-leg bound.
For good labels the pointwise excess costs just τ times that bound. -/
def discarded (w : ℝ) (a b : V) (Good : V → V → V → Prop) (τ : ℝ) : ℝ :=
  ∑ z, ∑ x, ∑ y, (if Good z x y then τ else 1) * fourLegs G J w a b z x y

theorem contact_excess (ι : V ↪ Γ) {w price τ : ℝ} (a b : V)
    (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w) (hc : 0 ≤ price) (hτ : 0 ≤ τ)
    {π : Γ → ℝ} (hp : ∀ v, 0 ≤ π v)
    (hleg : ∀ s t, w * correlation G J (pair s t) ≤ π (ι t - ι s))
    (Good : V → V → V → Prop)
    (hg : ∀ z x y, Good z x y →
      contact G J w a b z x y ≤ (price + τ) * fourLegs G J w a b z x y) :
    excess ι (contact G J w a b) (pole G J price a b) π ≤ discarded G J w a b Good τ := by
  refine sum_le_sum fun z _ => sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  obtain ⟨hn, hle⟩ := contact_bounds G J w a b z x y hJ
  have hn' := hn.trans hle
  by_cases g : Good z x y
  · rw [if_pos g]
    refine max_le ?_ (mul_nonneg hτ hn')
    have h := legs_le G J ι a b z x y hJ hw hc hleg
    linarith only [hg z x y g, h]
  · rw [if_neg g, one_mul]
    exact max_le ((sub_le_self _ (mul_nonneg (pole_nonneg G J a b z hJ hc)
      (mul_nonneg (hp _) (hp _)))).trans hle) hn'

/-- Finite version of eq:TVend, conditional on a good-label upper price
and a separate total mass lower estimate. The latter can be obtained by
integrating out both endpoints before applying a lower comparison. -/
theorem current_variation (ι : V ↪ Γ) {w price τ δ : ℝ} (a b : V)
    (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w) (hc : 0 ≤ price) (hτ : 0 ≤ τ)
    {π : Γ → ℝ} (hπ : HasSum π 1) (hp : ∀ v, 0 ≤ π v)
    (hleg : ∀ s t, w * correlation G J (pair s t) ≤ π (ι t - ι s))
    (Good : V → V → V → Prop)
    (hg : ∀ z x y, Good z x y →
      contact G J w a b z x y ≤ (price + τ) * fourLegs G J w a b z x y)
    (hl : (∑ z, pole G J price a b z) - tested G J ι w a b (fun _ => 1) ≤ δ)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |tested G J ι w a b f - (∑ z, pole G J price a b z) * reference π f| ≤
      2 * discarded G J w a b Good τ + δ := by
  have he := contact_excess G J ι a b hJ hw hc hτ hp hleg Good hg
  rw [← joint_contact G J ι w a b hJ] at hl ⊢
  exact variation ι _ (fun z => pole_nonneg G J a b z hJ hc) hπ hp he hl f hf

/-- After integrating both terminals, one current still goes from z to a
and the second has the unaltered weight w. The other response is a
charge of the row from b with that same weight. -/
def siteMass (w : ℝ) (a b z : V) : ℝ :=
  ∑ P : Set V, (∑ x, w *
    eventMass G J (pair z a) (pair z x) (fun N => cluster G N z = P)) *
      charge (row (remaining G J) (fun _ => w) b) P.toFinset z

theorem integrate_contact (w : ℝ) (a b z : V) :
    ∑ x, ∑ y, contact G J w a b z x y = siteMass G J w a b z := by
  unfold contact siteMass charge row
  simp only [mul_sum, ← sum_sub_distrib, sum_mul]
  rw [sum_comm]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun P _ => ?_
  ring

theorem tested_one (ι : V ↪ Γ) (w : ℝ) (a b : V) (hJ : ∀ e, 0 ≤ J e) :
    tested G J ι w a b (fun _ => 1) = ∑ z, siteMass G J w a b z := by
  rw [← joint_contact G J ι w a b hJ]
  simp only [joint, mul_one, integrate_contact]

theorem site_nonneg (w : ℝ) (a b z : V) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ siteMass G J w a b z := by
  rw [← integrate_contact]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => (contact_bounds G J w a b z x y hJ).1

/-- Pointwise lower bounds are needed only at retained sites, only after
summing both endpoints. Discarded sites contribute their pole masses. -/
theorem mass_deficit (ι : V ↪ Γ) (w price : ℝ) (a b : V) (hJ : ∀ e, 0 ≤ J e)
    (keep : V → Prop) (cost : V → ℝ)
    (hl : ∀ z, keep z → pole G J price a b z - siteMass G J w a b z ≤ cost z) :
    (∑ z, pole G J price a b z) - tested G J ι w a b (fun _ => 1) ≤
      ∑ z, if keep z then cost z else pole G J price a b z := by
  rw [tested_one G J ι w a b hJ, ← sum_sub_distrib]
  refine sum_le_sum fun z _ => ?_
  split
  · exact hl z ‹keep z›
  · exact sub_le_self _ (site_nonneg G J w a b z hJ)

def total (ι : V ↪ Γ) (w : ℝ) (a b : V) (f : Γ → ℝ) : ℝ :=
  ∑ x, ∑ y, w ^ 2 * (correlation G J (pair a x) * correlation G J (pair b y)) *
    f (ι x - ι y)

def apart (ι : V ↪ Γ) (w : ℝ) (a b : V) (f : Γ → ℝ) : ℝ :=
  ∑ x, ∑ y, w ^ 2 * disconnection G J a x b y * f (ι x - ι y)

theorem tested_apart (ι : V ↪ Γ) (w : ℝ) (a b : V) (f : Γ → ℝ) :
    tested G J ι w a b f + apart G J ι w a b f = total G J ι w a b f := by
  simp only [tested, apart, total, ← sum_add_distrib, ← add_mul, ← mul_add,
    interaction_add_disconnection]

theorem total_bound (ι : V ↪ Γ) (w : ℝ) (a b : V) (hJ : ∀ e, 0 ≤ J e)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |total G J ι w a b f| ≤ total G J ι w a b (fun _ => 1) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  have hn := mul_nonneg (sq_nonneg w) (mul_nonneg
    (correlation_nonneg G J (pair a x) hJ) (correlation_nonneg G J (pair b y) hJ))
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (hf _) hn

omit [Fintype E] [Fintype V] [LinearOrder V] [AddCommGroup Γ] in
private theorem covariance_bound {M T N U D A R L α σ : ℝ}
    (hd : N + D = M) (hv : U + A = T) (ht : |T| ≤ M) (hr : 0 ≤ R)
    (hn : |N - R| ≤ α) (hu : |U - R * L| ≤ α) (hs : |T - M * L| ≤ σ) :
    |M * A - D * T| ≤ 2 * M * α + R * σ := by
  have hm : 0 ≤ M := (abs_nonneg _).trans ht
  calc
    _ = |(N - R) * T - M * (U - R * L) + R * (T - M * L)| := by
      rw [← hd, ← hv]
      ring_nf
    _ ≤ |(N - R) * T| + |M * (U - R * L)| + |R * (T - M * L)| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
    _ ≤ α * M + M * α + R * σ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_mul, abs_of_nonneg hr]
      exact add_le_add (add_le_add (mul_le_mul hn ht (abs_nonneg _) ((abs_nonneg _).trans hn))
        (mul_le_mul_of_nonneg_left hu hm)) (mul_le_mul_of_nonneg_left hs hr)
    _ = _ := by ring

/-- Conditional centered bound for the law with separated roots. The
full mass M remains on both sides, so the identity applies at a free
boundary and when the mass vanishes. Only one unconditional test needs
an extra comparison with the reference distribution. -/
theorem current_covariance (ι : V ↪ Γ) {w price α σ : ℝ} (a b : V)
    (hJ : ∀ e, 0 ≤ J e) (hc : 0 ≤ price) {π : Γ → ℝ} (hπ : HasSum π 1)
    (hv : ∀ g, (∀ v, |g v| ≤ 1) →
      |tested G J ι w a b g - (∑ z, pole G J price a b z) * reference π g| ≤ α)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1)
    (hs : |total G J ι w a b f - total G J ι w a b (fun _ => 1) * reference π f| ≤ σ) :
    let M := total G J ι w a b (fun _ => 1)
    |M * apart G J ι w a b f - apart G J ι w a b (fun _ => 1) * total G J ι w a b f| ≤
      2 * M * α + (∑ z, pole G J price a b z) * σ := by
  have hn := hv (fun _ => 1) (fun _ => le_of_eq abs_one)
  rw [reference_one hπ, mul_one] at hn
  exact covariance_bound (tested_apart G J ι w a b _) (tested_apart G J ι w a b f)
    (total_bound G J ι w a b hJ f hf) (sum_nonneg fun z _ => pole_nonneg G J a b z hJ hc)
    hn (hv f hf) hs

end Current

section Shift

variable {Γ V : Type*} [AddCommGroup Γ]

/-- One-sided translation defect of a probability kernel on the full
group. In the lattice application this is small for a mesoscopic shift. -/
def shiftCost (π : Γ → ℝ) (d : Γ) : ℝ :=
  ∑' v, max (π v - π (v + d)) 0

theorem shift_summable {π : Γ → ℝ} (hπ : HasSum π 1) (hp : ∀ v, 0 ≤ π v) (d : Γ) :
    Summable (fun v => max (π v - π (v + d)) 0) :=
  Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
    (fun _ => max_le (sub_le_self _ (hp _)) (hp _)) hπ.summable

theorem reference_bound {π : Γ → ℝ} (hπ : HasSum π 1) (hp : ∀ v, 0 ≤ π v)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) : |reference π f| ≤ 1 := by
  have hs := summable_real_norm (reference_summable hπ hf)
  have h := hasSum_real_mul hπ hπ
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine (hs.tsum_le_tsum (g := fun p : Γ × Γ => π p.1 * π p.2) ?_ h.summable).trans ?_
  · intro p
    have hn := mul_nonneg (hp p.1) (hp p.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
    simpa using mul_le_mul_of_nonneg_left (hf (p.1 - p.2)) hn
  · simpa using h.tsum_eq.le

theorem translated_le [Fintype V] (ι : V ↪ Γ) {p : Γ → ℝ} (hs : Summable p)
    (hp : ∀ v, 0 ≤ p v) (a : V) : ∑ x, p (ι x - ι a) ≤ ∑' v, p v := by
  let shift : V ↪ Γ := ⟨fun x => ι x - ι a,
    fun _ _ h => ι.injective (sub_left_inj.mp h)⟩
  have h := hs.sum_le_tsum (univ.map shift) (fun v _ => hp v)
  rw [sum_map] at h
  exact h

theorem translated_mass [Fintype V] (ι : V ↪ Γ) {π : Γ → ℝ} (hπ : HasSum π 1)
    (hp : ∀ v, 0 ≤ π v) (a : V) : ∑ x, π (ι x - ι a) ≤ 1 :=
  (translated_le ι hπ.summable hp a).trans_eq hπ.tsum_eq

variable {E : Type*} [Fintype E] [Fintype V] [LinearOrder V]
variable (G : Bonds E V) (J : E → ℝ)

/-- The full pair weight can lose mass at a free boundary. -/
theorem total_one_le (ι : V ↪ Γ) {w : ℝ} (a b : V)
    (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w) {π : Γ → ℝ}
    (hπ : HasSum π 1) (hp : ∀ v, 0 ≤ π v)
    (hleg : ∀ s t, w * correlation G J (pair s t) ≤ π (ι t - ι s)) :
    total G J ι w a b (fun _ => 1) ≤ 1 := by
  have hn (s t) := mul_nonneg hw (correlation_nonneg G J (pair s t) hJ)
  calc
    _ ≤ (∑ x, π (ι x - ι a)) * ∑ y, π (ι y - ι b) := by
      rw [sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [mul_one, pow_two, mul_mul_mul_comm]
      exact mul_le_mul (hleg a x) (hleg b y) (hn b y) (hp _)
    _ ≤ 1 * 1 := mul_le_mul (translated_mass ι hπ hp a) (translated_mass ι hπ hp b)
      (sum_nonneg fun _ _ => hp _) zero_le_one
    _ = _ := one_mul _

/-- Centered comparison of the *unrestricted* pair with the reference.
No mixing theorem is needed for this step. One translation defect and
the row missing mass suffice. -/
theorem total_translation (ι : V ↪ Γ) {w : ℝ} (a b : V)
    (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w) {π : Γ → ℝ}
    (hπ : HasSum π 1) (hp : ∀ v, 0 ≤ π v)
    (hleg : ∀ s t, w * correlation G J (pair s t) ≤ π (ι t - ι s))
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    let M := total G J ι w a b (fun _ => 1)
    |total G J ι w a b f - M * reference π f| ≤ 2 * (shiftCost π (ι b - ι a) + (1 - M)) := by
  let R (z : V) : ℝ := if z = a then 1 else 0
  let Q (z x y : V) : ℝ :=
    if z = a then w ^ 2 * (correlation G J (pair a x) * correlation G J (pair b y)) else 0
  have hr (z) : 0 ≤ R z := by unfold R; split <;> simp
  have hr' : ∑ z, R z = 1 := by simp [R]
  have hj (g) : joint ι Q g = total G J ι w a b g := by
    unfold joint
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [Q, total]
    · intro z _ hz
      simp [Q, hz]
  let L := shiftCost π (ι b - ι a)
  have he : excess ι Q R π ≤ L := by
    unfold excess
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · change _ ≤ shiftCost π (ι b - ι a)
      calc
        _ ≤ (∑ x, π (ι x - ι a)) *
            ∑ y, max (π (ι y - ι b) - π (ι y - ι a)) 0 := by
          rw [sum_mul]
          refine sum_le_sum fun x _ => ?_
          rw [mul_sum]
          refine sum_le_sum fun y _ => ?_
          simp only [Q, R, if_true, one_mul, pow_two, mul_mul_mul_comm w w]
          refine max_le ?_ (mul_nonneg (hp _) (le_max_right _ _))
          have h := mul_le_mul (hleg a x) (hleg b y)
            (mul_nonneg hw (correlation_nonneg G J _ hJ)) (hp _)
          exact (sub_le_sub_right h _).trans (by
            rw [← mul_sub]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hp _))
        _ ≤ 1 * shiftCost π (ι b - ι a) := by
          refine mul_le_mul (translated_mass ι hπ hp a) ?_
            (sum_nonneg fun _ _ => le_max_right _ _) zero_le_one
          have h := translated_le ι (shift_summable hπ hp (ι b - ι a))
            (fun _ => le_max_right _ _) b
          simpa only [sub_add_sub_cancel, shiftCost] using h
        _ = _ := one_mul _
    · intro z _ hz
      simp [Q, R, hz]
  let M := total G J ι w a b (fun _ => 1)
  have hm : 0 ≤ 1 - M := sub_nonneg.mpr (total_one_le G J ι a b hJ hw hπ hp hleg)
  have hl : (∑ z, R z) - joint ι Q (fun _ => 1) ≤ 1 - M := by
    rw [hr', hj]
  have hv := variation ι Q hr hπ hp he hl f hf
  rw [hr', one_mul, hj] at hv
  calc
    _ = |total G J ι w a b f - reference π f + (1 - M) * reference π f| := by
      dsimp [M]
      ring_nf
    _ ≤ |total G J ι w a b f - reference π f| + |(1 - M) * reference π f| := abs_add_le _ _
    _ ≤ (2 * L + (1 - M)) + (1 - M) * 1 := by
      rw [abs_mul, abs_of_nonneg hm]
      exact add_le_add hv (mul_le_mul_of_nonneg_left (reference_bound hπ hp f hf) hm)
    _ = _ := by dsimp [L, M]; ring

/-- The full finite separated-root reduction. The two comparison
hypotheses have different quantifiers. The upper one is tested with
both endpoints fixed and the lower one is tested after integrating
them. The two sets of retained labels can be chosen independently. -/
theorem current_defect (ι : V ↪ Γ) {w price τ : ℝ} (a b : V)
    (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w) (hc : 0 ≤ price) (hτ : 0 ≤ τ)
    {π : Γ → ℝ} (hπ : HasSum π 1) (hp : ∀ v, 0 ≤ π v)
    (hleg : ∀ s t, w * correlation G J (pair s t) ≤ π (ι t - ι s))
    (Good : V → V → V → Prop)
    (hg : ∀ z x y, Good z x y →
      contact G J w a b z x y ≤ (price + τ) * fourLegs G J w a b z x y)
    (keep : V → Prop) (cost : V → ℝ)
    (hl : ∀ z, keep z → pole G J price a b z - siteMass G J w a b z ≤ cost z)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    let M := total G J ι w a b (fun _ => 1)
    let δ := ∑ z, if keep z then cost z else pole G J price a b z
    |M * apart G J ι w a b f - apart G J ι w a b (fun _ => 1) * total G J ι w a b f| ≤
      2 * M * (2 * discarded G J w a b Good τ + δ) +
      (∑ z, pole G J price a b z) * (2 * (shiftCost π (ι b - ι a) + (1 - M))) := by
  have hl' := mass_deficit G J ι w price a b hJ keep cost hl
  exact current_covariance G J ι a b hJ hc hπ
    (current_variation G J ι a b hJ hw hc hτ hπ hp hleg Good hg hl') f hf
    (total_translation G J ι a b hJ hw hπ hp hleg f hf)

end Shift

end
end IsingCurrent.Endpoint
