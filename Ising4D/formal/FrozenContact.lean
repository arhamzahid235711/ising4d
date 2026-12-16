import Ising4D.formal.FrozenPair
import Ising4D.formal.PriceQ
import Ising4D.formal.ChargeTemp
import Ising4D.formal.PriceTemp

/-!
# Matching the actual local thermal and quartic observables

The finite test for each contact is disconnection using paths confined
to the detector box. The incident couplings are βs with s in [0,1] at
both temperatures. A masked arm always keeps the full 1/χ endpoint
weight. The outer mark is localised separately from the contact test.
-/

namespace IsingLattice.Temperature
noncomputable section
open IsingCurrent IsingCurrent.Hellinger IsingCurrent.Detector CurrentSwitch Finset Real Filter
open IsingCurrent.ConnectedHit Charges Depleted Cylinder
open scoped Classical Topology

variable {S : Finset Site} {m d r l : ℕ} {β β' s ε θ B I K : ℝ}

def inspect (S : Finset Site) (a b : S) (d : ℕ) : Counts (bonds S) → Counts (bonds S) → ℝ :=
  onTotal (fun N => ¬ Joins (spinGraph S) N (above (spinGraph S) (spinRadius S) d) a b)
    (fun _ _ => 1)

theorem inspect_bound (S : Finset Site) (a b : S) (d : ℕ) (n k : Counts (bonds S)) :
    |inspect S a b d n k| ≤ 1 := onTotal_one_bound _ n k

theorem inspect_reads (S : Finset Site) (a b : S) (hd : d ≤ m) :
    PairObserves (insideCut S 0 m) (insideCut S 0 m) (inspect S a b d) := by
  intro n k n' k' hn hk
  have h (f) (hf : ¬ above (spinGraph S) (spinRadius S) d f) :
      (n+k) f = (n'+k') f := by
    have he : insideCut S 0 m f := by
      rw [insideCut,radiusAt,sub_zero]
      exact (not_lt.mp (not_or.mp hf).1).trans hd
    exact congrArg₂ (· + ·) (hn f he) (hk f he)
  simp only [inspect,onTotal,joins_congr _ _ _ _ a b h]

theorem inspect_local (β : ℝ) (j : bonds S → ℝ) (hj : ∀ f, 0 ≤ j f)
    (X : Set S) (a b : S) (d : ℕ) :
    starPair S β j X a b (inspect S a b d) =
      Price.localJ (spinGraph S) j a b
        (terminalWeight (palmWeight S β) X a) (terminalWeight (palmWeight S β) X b)
        (spinRadius S) d := by
  let F := inspect S a b d
  let w := palmWeight S β
  let H := fun y n => terminalWeight w X b y * observe (spinGraph S) j (pair b y) (F n)
  have hw (x y : S) (_ : y ∈ univ) :
      Summable (fun n => W (spinGraph S) j (pair a x) n * H y n) := by
    apply summable_observe _ _ _ _ (M := |terminalWeight w X b y| *
      (correlation (spinGraph S) j (pair b y) * 1))
    intro n
    rw [show H y n = _ from rfl, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (observe_abs_le _ _ _ hj (inspect_bound S a b d n)) (abs_nonneg _)
  have hs (x : S) :
      observe (spinGraph S) j (pair a x) (fun n => ∑ y, H y n) =
        ∑ y, observe (spinGraph S) j (pair a x) (H y) := by
    simp only [observe_eq_tsum]
    rw [← Summable.tsum_finsetSum (hw x)]
    simp only [mul_sum]
  have he : (fun _ : S => (chi β)⁻¹) = w := by funext; exact (one_div _).symm
  simp only [starPair,starTest,terminalObserve_eq_sum,he,Price.localJ,average]
  refine sum_congr rfl fun x _ => ?_
  change terminalWeight w X a x * observe (spinGraph S) j (pair a x)
    (fun n => ∑ y, H y n) = _
  rw [hs x,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  dsimp only [H,F,eventMass]
  rw [observe_const_mul,pairW_observe _ _ _ _ _ _ (onTotal_one_bound _), mul_assoc]
  rfl

/-- The profile with the integration variable held in units of β. -/
def contactProfile (S : Finset Site) (p : S) (X : Set S) (s : ℝ) :=
  eraseSites (spinGraph S) X (Price.incidentPath (spinGraph S) 1 p s)

theorem contactProfile_scale (β s : ℝ) (p : S) (X : Set S) :
    profile (contactProfile S p X s) β =
      eraseSites (spinGraph S) X (Price.incidentPath (spinGraph S) β p (β*s)) := by
  funext f
  unfold profile contactProfile eraseSites eraseBonds replaceOn Price.incidentPath
  split
  · simp
  split <;> simp

theorem contact_inner {F : Set Site} (hF : F ⊆ (↑(box r) : Set Site))
    (hr : r < m) (hs : s ∈ Set.Icc (0:ℝ) 1) (p : S) (hp : p.val = 0) :
    Inner S m (contactProfile S p (pullback S F) s) (pullback S F) := by
  have hz (a : S) (ha : a ∈ pullback S F ∨ a = p) : radiusAt S 0 a ≤ r := by
    rcases ha with ha|rfl
    · rw [radiusAt,sub_zero]
      exact maxRadius_le.mpr (hF ha)
    · simp [radiusAt,hp]
  refine ⟨?_,fun x hx => (hz x (Or.inl hx)).trans hr.le,?_⟩
  · intro f
    unfold contactProfile eraseSites eraseBonds replaceOn Price.incidentPath
    split
    · exact ⟨le_rfl,zero_le_one⟩
    split
    · exact hs
    · exact ⟨zero_le_one,le_rfl⟩
  · intro f hf
    have h : ¬incident (spinGraph S) (pullback S F) f ∧ ¬incident (spinGraph S) {p} f := by
      have hd := radiusAt_height S 0 f
      unfold insideCut at hf
      simp only [incident,Set.mem_singleton_iff]
      constructor
      · rintro (h|h)
        · exact hf ((hz _ (Or.inl h)).trans hr.le)
        · have := hz _ (Or.inl h)
          omega
      · rintro (h|h)
        · exact hf ((hz _ (Or.inr h)).trans hr.le)
        · have := hz _ (Or.inr h)
          omega
    simp [contactProfile,eraseSites,eraseBonds,replaceOn,h.1,Price.incidentPath,h.2]

theorem inspect_price (hβ : 0 ≤ β) (F : Set Site) (d : ℕ) (p a b : S) (hp : p.val = 0)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    windowPrice β (β*s) F d a.val b.val (star β) (star β) S =
      starPair S β (profile (contactProfile S p (pullback S F) s) β) (pullback S F) a b
        (inspect S a b d) := by
  rw [windowPrice_eq _ _ _ _ p _ _ hp,contactProfile_scale,inspect_local]
  · rfl
  · exact eraseSites_nonneg _ _ _ (Price.incidentPath_nonneg _ _ _ hβ (mul_nonneg hβ hs.1))

theorem inspect_q (hβ : 0 ≤ β) (d : ℕ) (a b : S) (ha : a.val = 0) :
    finiteLocalQ β b.val (box d) S =
      starPair S β (profile (fun _ => 1) β) ∅ a b (inspect S a b d) := by
  rw [localQ_price β S d a b ha,full_profile,inspect_local β _ (fun _ => hβ)]
  have hw (v : S) : terminalWeight (palmWeight S β) ∅ v = palmWeight S β := by
    funext x
    simp [terminalWeight]
  rw [hw,hw]

theorem short_root {a : Site} (ha : l1 a ≤ 1) (h : a ∈ S) (hm : 1 ≤ m) :
    radiusAt S 0 ⟨a,h⟩ ≤ m := by
  rw [radiusAt,sub_zero]
  exact (maxRadius_le_l1 a).trans (ha.trans hm)

variable (hβ : 0 ≤ β) (hs : Summable (G β)) (hβ' : 0 ≤ β') (hs' : Summable (G β'))

include hβ hs hβ' hs' in
theorem PairAgreement.q (q : PairAgreement β β' m ε)
    (hm : 1 ≤ m) (hd : d ≤ m) (e : Site) (he : l1 e ≤ 1) :
    |qR β e d - qR β' e d| ≤ ε := by
  apply le_of_tendsto ((finiteLocalQ_tendsto hβ hs e (box d)).sub
    (finiteLocalQ_tendsto hβ' hs' e (box d))).abs
  filter_upwards [q,eventually_site 0,eventually_site e] with S hS h0 he'
  let a : S := ⟨0,h0⟩
  let b : S := ⟨e,he'⟩
  rw [inspect_q hβ d a b rfl,inspect_q hβ' d a b rfl]
  exact hS _ _ (unmodified S m) a b (by simp [a,radiusAt]) (short_root he he' hm)
    _ (inspect_reads S a b hd) (inspect_bound S a b d)

include hβ hs hβ' hs' in
theorem PairAgreement.contact (q : PairAgreement β β' m ε) (hr : r < m) (hd : d ≤ m)
    {F : Set Site} (hF : F ⊆ (↑(box r) : Set Site)) (hu : s ∈ Set.Icc (0:ℝ) 1)
    {a b : Site} (ha : l1 a ≤ 1) (hb : l1 b ≤ 1) :
    |freeWindowPrice β (β*s) F d a b (star β) (star β) -
      freeWindowPrice β' (β'*s) F d a b (star β') (star β')| ≤ ε := by
  have ht {t : ℝ} (hn : 0 ≤ t) (ht : Summable (G t)) :=
    windowPrice_tendsto hn ht (show t*s ∈ Set.Icc 0 t from
      ⟨mul_nonneg hn hu.1,mul_le_of_le_one_right hn hu.2⟩) F d a b
      (Charges.star_bound hn ht) (Charges.star_bound hn ht)
  apply le_of_tendsto ((ht hβ hs).sub (ht hβ' hs')).abs
  filter_upwards [q,eventually_site 0,eventually_site a,eventually_site b]
    with S hS h0 ha' hb'
  let p : S := ⟨0,h0⟩
  let x : S := ⟨a,ha'⟩
  let y : S := ⟨b,hb'⟩
  rw [inspect_price hβ F d p x y rfl hu,inspect_price hβ' F d p x y rfl hu]
  exact hS _ _ (contact_inner hF hr hu p rfl) x y (short_root ha ha' (by omega))
    (short_root hb hb' (by omega)) _ (inspect_reads S x y hd) (inspect_bound S x y d)

include hβ hs hβ' hs' in
theorem Agreement.w (q : Agreement β β' m ε) (hd : d ≤ m) (hr : r < m) (hl : l ≤ m)
    (hp : PathScales θ B I K r l) (hrl : r ≤ l) (hK : 0 ≤ K)
    (ht : β ≤ θ) (ht' : β' ≤ θ) :
    |w β d r - w β' d r| ≤
      16*β*(2*ε) + 16*|β-β'| + 16*β'*(2*ε + 4*(K*pathProfile r l)) := by
  refine w_temp hβ hs hβ' hs' d hp hrl hK ht ht' (q.arms hβ hs hβ' hs' hl) ?_
  intro F hF
  apply U_temp hβ hs hβ' hs' F d
  intro s hu a b ha hb
  exact (q.pair hβ hs hβ' hs').contact hβ hs hβ' hs' hr hd hF hu ha hb

end
end IsingLattice.Temperature
