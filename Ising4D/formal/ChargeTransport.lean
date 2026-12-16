import Ising4D.formal.Omission
import Ising4D.formal.PalmTransport
import Ising4D.formal.EndpointMass

/-!
# Transport of an ordered charge and its weighted visit test

The retained sites form a deterministic finite set K. Recentring at
each visit changes the old root to its negative displacement. We keep
that indicator, including when handling the additive error in the
local charge. For arbitrary omitted sets only finite partial bounds
on the sum of spin products are required.
-/

namespace IsingLattice.Charges

open Finset IsingCurrent.Palm Loss
open scoped Classical
noncomputable section

variable {β : ℝ}

def member (z : Site) (P : Finset Site) : ℝ :=
  if z ∈ P then 1 else 0

def visits (β : ℝ) (a : Site) (K P : Finset Site) : ℝ :=
  ∑ z ∈ K, G β (z-a) * member (-z) P

def poles (β : ℝ) (a : Site) (K : Finset Site) : ℝ :=
  ∑ z ∈ K, G β (z-a) * G β z

theorem member_bounds (z : Site) (P : Finset Site) :
    0 ≤ member z P ∧ member z P ≤ 1 := by
  unfold member
  split <;> simp

theorem visits_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (K P : Finset Site) :
    0 ≤ visits β a K P ∧ visits β a K P ≤ chi β := by
  rw [← G_row_tsum β a]
  refine ⟨sum_nonneg fun z _ => mul_nonneg (G_nonneg hβ _) (member_bounds _ _).1,?_⟩
  exact (sum_le_sum fun z _ => mul_le_of_le_one_right (G_nonneg hβ _) (member_bounds _ _).2).trans
    ((G_row_summable hs a).sum_le_tsum K (fun _ _ => G_nonneg hβ _))

theorem visits_abs (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (K P : Finset Site) :
    |visits β a K P| ≤ chi β := by
  obtain ⟨hn,hu⟩ := visits_bounds hβ hs a K P
  rwa [abs_of_nonneg hn]

theorem sum_avg {ι α : Type*} (W : PalmWeights α) (K : Finset ι)
    (f : ι → α → ℝ) {M : ℝ} (h : ∀ i x, |f i x| ≤ M) :
    W.avg (fun x => ∑ i ∈ K, f i x) = ∑ i ∈ K, W.avg (f i) := by
  simp only [PalmWeights.avg,mul_sum]
  exact Summable.tsum_finsetSum (fun i _ => W.integrable (h i))

theorem member_abs (z : Site) (P : Finset Site) : |member z P| ≤ 1 := by
  obtain ⟨hn,hu⟩ := member_bounds z P
  rwa [abs_of_nonneg hn]

theorem visits_mean (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (K : Finset Site) :
    mean (palmLaw β 0) (visits β a K) ≤ 2 * poles β a K := by
  let W := Cylinder.palmWeights hβ hs 0
  have he (z : Site) : W.avg (member (-z)) = visit β (-z) := by
    simp only [PalmWeights.avg,visit,palmJoint,member,and_self]
    rfl
  have hb (z : Site) (P) : |G β (z-a) * member (-z) P| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (G_nonneg hβ _)]
    exact (mul_le_of_le_one_right (G_nonneg hβ _) (member_abs _ _)).trans (G_le_one hβ _)
  rw [show mean (palmLaw β 0) (visits β a K) =
    ∑ z ∈ K, W.avg (fun P => G β (z-a) * member (-z) P) from sum_avg W K _ hb,
    poles,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [W.avg_mul,he,mul_left_comm]
  have hu := (visit_bounds hβ hs (-z)).2
  rw [G_neg hβ] at hu
  exact mul_le_mul_of_nonneg_left hu (G_nonneg hβ _)

/-- One-site re-rooting keeps the old-root visit in the same test. -/
theorem reroot (hβ : 0 ≤ β) (z : Site) (V : Finset Site → ℝ) :
    mean (palmLaw β 0) (fun P => member z P * V ((shiftCluster z).symm P)) =
    mean (palmLaw β 0) (fun P => member (-z) P * V P) := by
  have hw (P : Finset Site) : palmLaw β 0 P * member z P = palmLaw β z P * member 0 P := by
    by_cases hz : z ∈ P
    · by_cases ho : 0 ∈ P
      · rw [palmLaw_reroot β ho hz]
        simp [member,ho,hz]
      · have he : palmLaw β 0 P = 0 :=
          Classical.byContradiction fun h => ho (palmLaw_root hβ _ _ h)
        simp [member,ho,he]
    · have he : palmLaw β z P = 0 :=
        Classical.byContradiction fun h => hz (palmLaw_root hβ _ _ h)
      simp [member,hz,he]
  unfold mean
  rw [← (shiftCluster z).tsum_eq]
  refine tsum_congr fun P => ?_
  have he : 0 ∈ shiftCluster z P ↔ -z ∈ P := by
    have hm : -z+z ∈ shiftCluster z P ↔ -z ∈ P := by
      change shift z (-z) ∈ P.map (shift z) ↔ _
      exact Finset.mem_map' (shift z)
    simpa only [neg_add_cancel] using hm
  have hp := palmLaw_shift hβ 0 z P
  rw [zero_add] at hp
  simp only [Equiv.symm_apply_apply]
  rw [← mul_assoc,hw,hp,← mul_assoc]
  simp only [member,he]

theorem score_finite (β : ℝ) (a : Site) (u : Price) (K P : Finset Site) :
    score β a u ↑K P = ∑ z ∈ K, G β (z-a) * (member z P * u P z) := by
  have he : onSet (↑K : Set Site) P = K.filter (· ∈ P) := by
    ext z
    simp only [onSet,mem_filter,mem_coe,and_comm]
  rw [score,he,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ P <;> simp [hz,member]

/-- A pointwise bound after shifting the charge to the origin. -/
theorem transport (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (K : Finset Site)
    {u : Price} (hu : ∀ P z, 0 ≤ u P z ∧ u P z ≤ 1) {V : Finset Site → ℝ} {M : ℝ}
    (hv : ∀ P, |V P| ≤ M) (hg : ∀ z ∈ K, ∀ P, z ∈ P → u P z ≤ V ((shiftCluster z).symm P)) :
    meanScore β 0 a u ↑K ≤ mean (palmLaw β 0) (fun P => visits β a K P * V P) := by
  let W := Cylinder.palmWeights hβ hs 0
  have ha (z : Site) (P) : |G β (z-a) * (member z P * u P z)| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (G_nonneg hβ _),abs_of_nonneg (hu P z).1]
    exact (mul_le_of_le_one_right (G_nonneg hβ _)
      ((mul_le_of_le_one_right (abs_nonneg _) (hu P z).2).trans (member_abs _ _))).trans
      (G_le_one hβ _)
  have hb (z : Site) (P) : |G β (z-a) * member (-z) P * V P| ≤ M := by
    rw [abs_mul,abs_mul,abs_of_nonneg (G_nonneg hβ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right (G_nonneg hβ _) (member_abs _ _)).trans (G_le_one hβ _))).trans (hv P)
  have he : score β a u ↑K =
      fun P => ∑ z ∈ K, G β (z-a) * (member z P * u P z) := funext (score_finite _ _ _ _)
  change W.avg (score β a u ↑K) ≤ W.avg (fun P => visits β a K P * V P)
  rw [he,sum_avg W K _ ha]
  simp_rw [visits,sum_mul]
  rw [sum_avg W K _ hb]
  refine sum_le_sum fun z hz => ?_
  simp_rw [mul_assoc]
  rw [W.avg_mul,W.avg_mul]
  refine mul_le_mul_of_nonneg_left ?_ (G_nonneg hβ _)
  have hr : W.avg (fun P => member z P * V ((shiftCluster z).symm P)) =
      W.avg (fun P => member (-z) P * V P) := reroot hβ z V
  rw [← hr]
  have hf (P) : |member z P * u P z| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (hu P z).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu P z).2).trans (member_abs _ _)
  have hf' (P) : |member z P * V ((shiftCluster z).symm P)| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (member_abs _ _)).trans (hv _)
  refine W.avg_le hf hf' fun P => ?_
  by_cases hzP : z ∈ P
  · exact mul_le_mul_of_nonneg_left (hg z hz P hzP) (member_bounds _ _).1
  · simp [member,hzP]

theorem score_crude (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site)
    {u : Price} (hu : ∀ P z, 0 ≤ u P z ∧ u P z ≤ 1) (K : Finset Site) :
    meanScore β 0 a u ↑K ≤ 2 * poles β a K := by
  have ht := transport hβ hs a K hu (V := fun _ => 1) (M := 1)
    (fun _ => by simp) (fun z _ P _ => (hu P z).2)
  simp only [mul_one] at ht
  exact ht.trans (visits_mean hβ hs a K)

/-- Exceptional sites may extend to infinity. Only their deterministic
partial weighted sums appear in this hypothesis. -/
theorem exceptional (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site)
    {u : Price} (hu : ∀ P z, 0 ≤ u P z ∧ u P z ≤ 1) (A : Set Site)
    {d : ℝ} (hd : ∀ K : Finset Site, ↑K ⊆ A → poles β a K ≤ d) :
    meanScore β 0 a u A ≤ 2 * d := by
  let W := Cylinder.palmWeights hβ hs 0
  apply (W.integrable (score_abs hβ hs a hu A)).tsum_le_of_sum_le
  intro T
  let K := onSet A (T.biUnion id)
  have hk : (↑K : Set Site) ⊆ A := fun _ h => (mem_filter.mp h).2
  have he (P) (hp : P ∈ T) : onSet A P = onSet (↑K) P := by
    have hsub : P ⊆ T.biUnion id := subset_biUnion_of_mem id hp
    ext z
    simp only [K,onSet,mem_filter,mem_coe]
    exact ⟨fun h => ⟨h.1,hsub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  refine le_trans ?_ ((score_crude hβ hs a hu K).trans
    (mul_le_mul_of_nonneg_left (hd K hk) (by norm_num)))
  have hq (P) (hp : P ∈ T) : W.w P * score β a u A P = W.w P * score β a u ↑K P := by
    rw [score,score,he P hp]
  rw [sum_congr rfl hq]
  refine (W.integrable (score_abs hβ hs a hu ↑K)).sum_le_tsum T (fun P _ => ?_)
  exact mul_nonneg (W.nonneg P) (sum_nonneg fun z _ =>
    mul_nonneg (G_nonneg hβ _) (hu P z).1)

theorem split_score (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site)
    {u : Price} (hu : ∀ P z, 0 ≤ u P z ∧ u P z ≤ 1) (A : Set Site)
    (K : Finset Site) (hk : ↑K ⊆ A) :
    meanScore β 0 a u A = meanScore β 0 a u ↑K + meanScore β 0 a u (A \ ↑K) := by
  let W := Cylinder.palmWeights hβ hs 0
  change W.avg (score β a u A) = W.avg (score β a u ↑K) + W.avg (score β a u (A \ ↑K))
  rw [← W.avg_add (score_abs hβ hs a hu _) (score_abs hβ hs a hu _)]
  refine congrArg W.avg (funext fun P => ?_)
  have he : onSet A P = onSet (↑K) P ∪ onSet (A \ ↑K) P := by
    ext z
    simp only [onSet,mem_filter,mem_union,Set.mem_diff,mem_coe]
    by_cases hz : z ∈ K <;> simp [hz]
    exact fun _ => hk hz
  have hm (D : Set Site) (z) : z ∈ onSet D P ↔ z ∈ P ∧ z ∈ D := mem_filter
  have hd : Disjoint (onSet (↑K) P) (onSet (A \ ↑K) P) :=
    disjoint_left.mpr fun _ h h' => ((hm _ _).mp h').2.2 ((hm _ _).mp h).2
  rw [score,he,sum_union hd]
  rfl

theorem transport_range (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site)
    {u : Price} (hu : ∀ P z, 0 ≤ u P z ∧ u P z ≤ 1) (A : Set Site)
    (K : Finset Site) (hk : ↑K ⊆ A) {V : Finset Site → ℝ} {M d : ℝ}
    (hv : ∀ P, |V P| ≤ M) (hg : ∀ z ∈ K, ∀ P, z ∈ P → u P z ≤ V ((shiftCluster z).symm P))
    (hd : ∀ T : Finset Site, ↑T ⊆ A \ ↑K → poles β a T ≤ d) :
    meanScore β 0 a u A ≤ mean (palmLaw β 0) (fun P => visits β a K P * V P) + 2*d := by
  rw [split_score hβ hs a hu A K hk]
  exact add_le_add (transport hβ hs a K hu hv hg) (exceptional hβ hs a hu _ hd)
/-- The weighted sum has a second moment with a uniform constant even
if its pole is in the retained set. -/
theorem visits_second (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (K : Finset Site) :
    mean (palmLaw β 0) (fun P => visits β a K P ^ 2) ≤ 6 * infiniteBubble β ^ 2 := by
  let W := Cylinder.palmWeights hβ hs 0
  let A := K ×ˢ K
  let g := fun z : Site × Site => G β (z.1-a) * G β (z.2-a)
  let p := fun z : Site × Site => palmJoint (palmLaw β 0) (-z.1) (-z.2)
  let f := fun (z : Site × Site) (P : Finset Site) =>
    g z * (if -z.1 ∈ P ∧ -z.2 ∈ P then 1 else 0)
  have hf (z P) : |f z P| ≤ 1 := by
    have hg : |g z| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ g z from mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _))]
      exact (mul_le_of_le_one_right (G_nonneg hβ _) (G_le_one hβ _)).trans (G_le_one hβ _)
    unfold f
    split <;> simp [hg]
  have he (P : Finset Site) : visits β a K P ^ 2 = ∑ z ∈ A, f z P := by
    rw [visits,pow_two,sum_mul_sum,sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : -x ∈ P <;> by_cases hy : -y ∈ P <;> simp [f,g,member,hx,hy]
  have hev (z : Site × Site) : W.avg (f z) = g z * p z := W.avg_mul _ _
  have hp : (∑ z ∈ A, p z ^ 2) ≤ 36 * infiniteBubble β ^ 2 := by
    let e : Site × Site ↪ Site × Site :=
      ⟨fun z => (-z.1,-z.2),fun _ _ h => Prod.ext (neg_injective (Prod.mk.inj h).1)
        (neg_injective (Prod.mk.inj h).2)⟩
    let D := A.map e
    let S := D.image Prod.fst ∪ D.image Prod.snd ∪ D.image (fun z => z.1-z.2)
    have hi (z : Site × Site) (hz : z ∈ D) : z.1 ∈ S ∧ z.2 ∈ S ∧ z.1-z.2 ∈ S :=
      ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hz)),
       mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hz)),
       mem_union_right _ (mem_image_of_mem _ hz)⟩
    have h := common_pairs_bound hβ hs D S hi
    rw [(common_pairs_sum hβ hs D).tsum_eq,show D = A.map e by rfl,sum_map] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _)
        ((G_sq_summable hβ hs).sum_le_tsum S (fun _ _ => sq_nonneg _)) 2) (by norm_num))
  have hg : (∑ z ∈ A, g z ^ 2) ≤ infiniteBubble β ^ 2 := by
    let e : Site ↪ Site := ⟨fun z => z-a,fun _ _ h => sub_left_inj.mp h⟩
    have h := (G_sq_summable hβ hs).sum_le_tsum (K.map e) (fun _ _ => sq_nonneg _)
    rw [sum_map] at h
    have hh := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) h 2
    rw [pow_two (∑ _ ∈ K, _),sum_mul_sum] at hh
    rw [sum_product]
    simp only [g,mul_pow]
    exact hh
  change W.avg (fun P => visits β a K P ^ 2) ≤ _
  simp_rw [he]
  rw [sum_avg W A f hf]
  simp_rw [hev]
  have hm : (∑ z ∈ A, g z * p z) ≤ ∑ z ∈ A, (3 * g z ^ 2 + (1/12) * p z ^ 2) := by
    refine sum_le_sum fun z _ => ?_
    linarith only [sq_nonneg (6 * g z - p z)]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hm
  linarith only [hm,hg,hp]

/-- Only the original joint test needs an upper-tail correction. -/
theorem uncap {α : Type*} (W : PalmWeights α) {Y V : α → ℝ} {C M L w δ D : ℝ}
    (hc : 0 < C) (hw : 0 ≤ w) (hy : ∀ x, 0 ≤ Y x)
    (hl : ∀ x, |Y x| ≤ L) (hv : ∀ x, |V x| ≤ M) (hm : 0 ≤ M)
    (h₂ : W.avg (fun x => Y x ^ 2) ≤ D)
    (hcov : W.avg (fun x => min (Y x) C * V x) ≤ w * W.avg (fun x => min (Y x) C) + δ) :
    W.avg (fun x => Y x * V x) ≤ w * W.avg Y + δ + M / C * D := by
  let X := fun x => min (Y x) C
  have hx (x) : |X x| ≤ L := by
    rw [abs_of_nonneg (show 0 ≤ X x from le_min (hy x) hc.le)]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hl x))
  have hy₂ (x) : |Y x ^ 2| ≤ L ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hl x) 2
  have hY (x) : |Y x * V x| ≤ L * M := by
    rw [abs_mul]
    exact mul_le_mul (hl x) (hv x) (abs_nonneg _) ((abs_nonneg _).trans (hl x))
  have hX (x) : |X x * V x| ≤ L * M := by
    rw [abs_mul]
    exact mul_le_mul (hx x) (hv x) (abs_nonneg _) ((abs_nonneg _).trans (hx x))
  have hk : 0 ≤ M / C := div_nonneg hm hc.le
  have hQ (x) : |M / C * Y x ^ 2| ≤ M / C * L ^ 2 := by
    rw [abs_mul,abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (hy₂ x) hk
  have hsum (x) : |X x * V x + M / C * Y x ^ 2| ≤ L*M + M / C * L ^ 2 :=
    (abs_add _ _).trans (add_le_add (hX x) (hQ x))
  have hpoint (x) : Y x * V x ≤ X x * V x + M / C * Y x ^ 2 := by
    by_cases hb : Y x ≤ C
    · rw [show X x = Y x from min_eq_left hb]
      exact le_add_of_nonneg_right (mul_nonneg hk (sq_nonneg _))
    · have hb' := (not_le.mp hb).le
      rw [show X x = C from min_eq_right hb']
      have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hv x)) (sub_nonneg.mpr hb')
      have h2 := mul_le_mul_of_nonneg_right hb' (mul_nonneg hk (hy x))
      have h3 : C * (M / C * Y x) = M * Y x := by
        rw [← mul_assoc,mul_div_cancel₀ _ hc.ne']
      rw [h3] at h2
      linarith only [h1,h2,mul_nonneg hc.le hm]
  have h := W.avg_le hY hsum hpoint
  rw [W.avg_add hX hQ,W.avg_mul] at h
  exact h.trans (add_le_add (hcov.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (W.avg_le hx hl (fun _ => min_le_left _ _)) hw) _))
    (mul_le_mul_of_nonneg_left h₂ hk))

/-- A scalar one-sided comparison for a bounded test, with explicit loss
when removing the cap. V may include a nonnegative uniform local error.
The deterministic exceptional estimate keeps both spin factors. -/
theorem score_budget (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site)
    {u : Price} (hu : ∀ P z, 0 ≤ u P z ∧ u P z ≤ 1) (A : Set Site)
    (K : Finset Site) (hk : ↑K ⊆ A) {V : Finset Site → ℝ} {M d C w δ : ℝ}
    (hv : ∀ P, |V P| ≤ M) (hg : ∀ z ∈ K, ∀ P, z ∈ P → u P z ≤ V ((shiftCluster z).symm P))
    (hd : ∀ T : Finset Site, ↑T ⊆ A \ ↑K → poles β a T ≤ d)
    (hc : 0 < C) (hw : 0 ≤ w)
    (hcov : mean (palmLaw β 0) (fun P => min (visits β a K P) C * V P) ≤
      w * mean (palmLaw β 0) (fun P => min (visits β a K P) C) + δ) :
    meanScore β 0 a u A ≤ 2 * w * poles β a K + δ + M / C * (6 * infiniteBubble β ^ 2) + 2*d := by
  let W := Cylinder.palmWeights hβ hs 0
  have h := uncap W hc hw (fun P => (visits_bounds hβ hs a K P).1) (visits_abs hβ hs a K) hv
    ((abs_nonneg _).trans (hv ∅)) (visits_second hβ hs a K) hcov
  have hm : w * W.avg (visits β a K) ≤ 2 * w * poles β a K := by
    rw [mul_comm 2 w,mul_assoc]
    exact mul_le_mul_of_nonneg_left (visits_mean hβ hs a K) hw
  exact (transport_range hβ hs a hu A K hk hv hg hd).trans
    (add_le_add_right (h.trans (add_le_add_right (add_le_add_right hm _) _)) _)

end
end IsingLattice.Charges
