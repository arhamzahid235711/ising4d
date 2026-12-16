import Ising4D.formal.RemoteVisit
import Ising4D.formal.PriceFamily
import Ising4D.formal.ChargeTransport

/-!
# Remote overlap tested on the free Palm component

The finite-volume reciprocal kernel depends on the volume. A single
total variation bound transfers all such tests to the actual earlier
holes in the full lattice. The denominator used at the remote mark is
the full two-point function throughout.
-/

namespace IsingLattice.Narrow

noncomputable section

open IsingCurrent Price Ordered Detector HitSquare ConnectedHit Charges
open Depleted Finset Filter
open scoped Classical Topology

variable {S : Finset Site} {β γ B C ε ξ : ℝ} {m D : ℕ} {a v : S}

def localHoles (S : Finset Site) (v : S) (m : ℕ) (P : Finset Site) : Set S :=
  pullback S (P : Set Site) ∩ hitRegion S v.val m

def score (S : Finset Site) (γ : ℝ) (v : S) (m : ℕ) (P : Finset Site) : ℝ :=
  if v.val ∈ P then singleInverse (markRef S γ v m) (localHoles S v m P) else 0

theorem score_bounds (hγ : 0 ≤ γ) (hs : Summable (G γ)) (v : S) (m : ℕ) (P : Finset Site) :
    0 ≤ score S γ v m P ∧ score S γ v m P ≤ member v.val P := by
  unfold score member
  split
  · have hh := weight_nonneg_palm (S:=S) hγ hs
    exact integral_unit (remote_nonneg _ _ _ _ _ _ (fun _ => hγ) hh hh)
      (remote_unit _ _ _ _ _ (fun _ => hγ) hh (palm_row_le S hγ hs v))
      (fun _ => price_bounds _ _)
  · exact ⟨le_rfl,le_rfl⟩

theorem score_unit (hγ : 0 ≤ γ) (hs : Summable (G γ)) (v : S) (m : ℕ) (P : Finset Site) :
    |score S γ v m P| ≤ 1 := by
  obtain ⟨hn,hu⟩ := score_bounds hγ hs v m P
  exact (abs_of_nonneg hn).trans_le (hu.trans (member_bounds _ _).2)

theorem finite_score (hγ : 0 ≤ γ) (hs : Summable (G γ)) (z : ReverseAt S γ a v m ε) :
    (∑' P, finitePalm S γ a.val P * score S γ v m P) ≤
      2*G γ (v.val-a.val)*(pairInverse (markRef S γ v m) + ε) +
        2*(∑ x, palmWeight S γ x * singleHit (spinGraph S) (fun _ => γ)
          (hitRegion S v.val m) a x)^2 := by
  rw [finitePalm_test]
  have h := z.inverse_visit (palm_row_le S hγ hs a) (by simp [radiusAt])
  apply le_trans _ h
  apply le_of_eq
  refine sum_congr rfl fun P _ => congrArg (markedVolume S γ a P * ·) ?_
  have he : localHoles S v m (liftCluster S P) = P ∩ hitRegion S v.val m := by
    ext x
    simp [localHoles,pullback,mem_liftCluster]
  simp only [score,mem_liftCluster,he]
  rfl

/-- Uniform for signed unit tests which may depend on S. -/
theorem true_test (hγ : 0 ≤ γ) (hs : Summable (G γ)) (a : Site)
    (S : Finset Site) (f : Finset Site → ℝ) (hf : ∀ P, |f P| ≤ 1) :
    (Cylinder.palmWeights hγ hs a).avg f ≤ (∑' P, finitePalm S γ a P * f P) +
      ∑' P, |finitePalm S γ a P - palmLaw γ a P| := by
  have ht : Summable (fun P => finitePalm S γ a P * f P) :=
    summable_of_ne_finset_zero (s:=S.powerset) fun P h => by
      rw [finitePalm_zero S γ a P h,zero_mul]
  rw [← ht.tsum_add (finitePalm_l1 hγ hs a S).summable]
  apply ((Cylinder.palmWeights hγ hs a).integrable hf).tsum_le_tsum _
    (ht.add (finitePalm_l1 hγ hs a S).summable)
  intro P
  have hu := mul_le_of_le_one_right (abs_nonneg (finitePalm S γ a P - palmLaw γ a P)) (hf P)
  rw [← abs_mul] at hu
  change palmLaw γ a P * f P ≤ _
  linarith only [(neg_le_abs _).trans hu]

def hitNumerator (B C : ℝ) (m : ℕ) : ℝ :=
  windowFactor B * (144 * C * 1) * ((m : ℝ)^2 * crossingLog m)

theorem single_hit_row (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hub : γ ≤ β)
    (a v : S) (ha : 4*m ≤ maxRadius (v.val-a.val)) :
    (∑ x, palmWeight S γ x * singleHit (spinGraph S) (fun _ => γ)
      (hitRegion S v.val m) a x) ≤ hitNumerator B C m / (1+(maxRadius (v.val-a.val) : ℝ))^2 := by
  have hh := weight_nonneg_palm (S:=S) hγ hs
  have hg : 4*m ≤ radiusAt S v.val a := by simpa [radiusAt,maxRadius_symm a.val v.val] using ha
  have ht := hitbox_row hβ hB hC hIR hm S (fun _ => γ) (fun _ => γ) (fun _ => hγ)
    le_rfl (fun _ => hub) v.val a hg ∅ (palmWeight S γ) hh zero_le_one
    (fun z _ => terminal_cap_palm hγ hs (fun _ => γ) (fun _ => hγ)
      (fun _ => le_rfl) z _ le_rfl)
  simp only [terminalWeight,Set.mem_empty_iff_false,or_self,if_false,radiusAt,
    maxRadius_symm a.val v.val] at ht
  exact le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (singleHit_le_supplemented _ _ _ _ _ (fun _ => hγ)) (hh x)) ht


def hitLoss (B C ξ : ℝ) (m D : ℕ) : ℝ :=
  2 * (hitNumerator B C m)^2 / (ξ * (1+(D:ℝ))^2)

theorem score_hit_loss (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hub : γ ≤ β)
    (a v : S) (ha : 4*m ≤ D) (hd : D ≤ maxRadius (v.val-a.val))
    (hx : 0 < ξ) (he : adequate γ ξ (v.val-a.val)) :
    2*(∑ x, palmWeight S γ x * singleHit (spinGraph S) (fun _ => γ)
      (hitRegion S v.val m) a x)^2 ≤ G γ (v.val-a.val) * hitLoss B C ξ m D := by
  have hr := single_hit_row hβ hB hC hIR hm hγ hs hub a v (ha.trans hd)
  have hp : 0 ≤ (∑ x, palmWeight S γ x * singleHit (spinGraph S) (fun _ => γ)
      (hitRegion S v.val m) a x) :=
    sum_nonneg fun x _ => mul_nonneg (weight_nonneg_palm hγ hs x)
      (singleHit_nonneg _ _ _ _ _ (fun _ => hγ))
  have hℝ : (D:ℝ) ≤ (maxRadius (v.val-a.val) : ℝ) := by exact_mod_cast hd
  have hs' : ξ * (1+(D:ℝ))^2 ≤ G γ (v.val-a.val) * ((1+(maxRadius (v.val-a.val):ℝ))^2)^2 := by
    rw [sq ((1+(maxRadius (v.val-a.val):ℝ))^2),← mul_assoc]
    exact mul_le_mul he (by gcongr) (by positivity) (hx.le.trans he)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hr 2) (by norm_num))
  rw [hitLoss,div_pow,← mul_div_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hs' (sq_nonneg (hitNumerator B C m))]

/-- The extra δ here is the finite-to-free test cost *relative* to p.
The volume threshold is allowed to depend on the finite set V of marks. -/
theorem score_eventually (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (hm : CrossingReady β B m)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hub : γ ≤ β)
    (ha : 4*m ≤ D) (hx : 0 < ξ) (V : Finset Site) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ S : Finset Site in atTop, ∀ a v : S, a.val = 0 → v.val ∈ V →
      D ≤ maxRadius v.val → adequate γ ξ v.val → ReverseAt S γ a v m ε →
      (Cylinder.palmWeights hγ hs 0).avg (score S γ v m) ≤
        G γ v.val * (2*(pairInverse (markRef S γ v m) + ε) + hitLoss B C ξ m D + δ) := by
  refine (eventually_all_finset V (l:=atTop) (p := fun y (S : Finset Site) => ∀ a v : S, a.val = 0 → v.val = y →
      D ≤ maxRadius y → adequate γ ξ y → ReverseAt S γ a v m ε →
      (Cylinder.palmWeights hγ hs 0).avg (score S γ v m) ≤
        G γ y * (2*(pairInverse (markRef S γ v m) + ε) + hitLoss B C ξ m D + δ))).mpr
    ?_ |>.mono (fun S hh a v ho hv => hh _ hv a v ho rfl)
  intro y _
  by_cases hy : adequate γ ξ y
  · have hp := pos_of_mul_pos_left (hx.trans_le hy) (sq_nonneg _)
    have ht := (finitePalm_tv_tendsto hγ hs 0).eventually (gt_mem_nhds (mul_pos hp hδ))
    filter_upwards [ht] with S h a v ho hv hd _ hz
    subst y
    apply (true_test hγ hs 0 S _ (score_unit hγ hs v m)).trans
    have hf := finite_score hγ hs hz
    have hu := score_hit_loss hβ hB hC hIR hm hγ hs hub a v ha
      (by simpa [ho] using hd) hx (by simpa [ho] using hy)
    rw [ho,sub_zero] at hf hu
    linarith only [hf,hu,h]
  · exact Eventually.of_forall fun _ _ _ _ _ _ h => (hy h).elim

end
end IsingLattice.Narrow
