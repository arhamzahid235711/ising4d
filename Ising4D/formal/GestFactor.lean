import Ising4D.formal.GestExterior
import Ising4D.formal.PriceFactor
import Ising4D.formal.GridIncident
import Ising4D.formal.NarrowGrid

/-!
# Tested disconnection in the jointly depleted graph

The strengths at the origin may be varied anywhere from zero to β.
The inner mask X and outer mask W are arbitrary sets, including
infinite W. Both reference rows retain the original susceptibility
denominator, with independent roots in the exterior test.
-/

namespace IsingLattice.Gest

noncomputable section

open IsingCurrent Detector Charges Cylinder Filter Thermal Narrow
open scoped Classical Topology

variable {β u δ : ℝ} {m M : ℕ} {X W : Set Site}

theorem varied_both (hβ : 0 ≤ β) (hu : u ∈ Set.Icc 0 β) (X W : Set Site) (e : Edge) :
    varied β u (X ∪ W) e = min (varied β u X e) (varied β β W e) := by
  have he : incident latticeGraph (X ∪ W) e ↔
      incident latticeGraph X e ∨ incident latticeGraph W e := by
    simp only [incident,Set.mem_union]
    tauto
  have hh := Price.incidentPath_nonneg latticeGraph β 0 hβ hu.1 e
  have hv : Price.incidentPath latticeGraph β 0 u e ≤ β := by
    unfold Price.incidentPath
    split
    · exact hu.2
    · exact le_rfl
  have hm : Price.incidentPath latticeGraph β 0 β e = β := by simp [Price.incidentPath]
  by_cases hx : incident latticeGraph X e <;> by_cases hw : incident latticeGraph W e <;>
    simp only [varied,eraseSites,eraseBonds,replaceOn,he,hx,hw,or_true,true_or,or_false,
      if_true,if_false,Pi.zero_apply,hm,min_self,min_eq_left hv,min_eq_left hβ,min_eq_right hh]

theorem varied_changes (hβ : 0 ≤ β) (hu : u ∈ Set.Icc 0 β)
    (hx : ∀ x ∈ X, maxRadius x < m) (hw : ∀ x ∈ W, M+1 < maxRadius x) (hm : 1 ≤ m) :
    Grid.Changes β 0 m M (varied β u X) (varied β β W) (varied β u (X ∪ W)) X W := by
  refine ⟨⟨varied_nonneg hβ hu.1 _,varied_le hβ hu.2 _⟩,
    ⟨varied_nonneg hβ hβ _,varied_le hβ le_rfl _⟩,varied_both hβ hu _ _,?_,?_,?_,?_⟩
  · intro e he
    have hi := (Grid.height_step 0 e).1
    simp only [Grid.innerSide,sub_zero] at hi he
    have h₁ : ¬ incident latticeGraph X e := by
      change ¬(e.val.1 ∈ X ∨ e.val.2 ∈ X)
      exact not_or.mpr ⟨fun h => by have := hx _ h; omega,fun h => by have := hx _ h; omega⟩
    have h₂ : ¬ incident latticeGraph {0} e := by
      change ¬(e.val.1 ∈ ({0} : Set Site) ∨ e.val.2 ∈ ({0} : Set Site))
      simp only [Set.mem_singleton_iff]
      rintro (h|h) <;> simp only [h,maxRadius_zero] at hi he <;> omega
    simp [varied,eraseSites,eraseBonds,replaceOn,h₁,Price.incidentPath,h₂]
  · intro e he
    have hi := (Grid.height_step 0 e).2
    simp only [Grid.outerSide,sub_zero] at hi he
    have h₁ : ¬ incident latticeGraph W e := by
      change ¬(e.val.1 ∈ W ∨ e.val.2 ∈ W)
      exact not_or.mpr ⟨fun h => by have := hw _ h; omega,fun h => by have := hw _ h; omega⟩
    simp [varied,eraseSites,eraseBonds,replaceOn,h₁,Price.incidentPath]
  · exact fun x h => by simpa only [sub_zero] using (hx x h).le
  · exact fun x h => by simpa only [sub_zero] using (Nat.lt_succ_self _).trans (hw x h)

theorem arm_products (hβ : 0 ≤ β)
    (q : Grid.Comparison β 0 (fun _ => (chi β)⁻¹) m m M δ) :
    ∀ᶠ S : Finset Site in atTop, ∀ {u : ℝ} {X W : Set Site} {a z : S},
      u ∈ Set.Icc 0 β → (∀ x ∈ X, maxRadius x < m) → (∀ x ∈ W, M+1 < maxRadius x) →
      1 ≤ m → spinRadius S a ≤ m → spinRadius S z ≤ m →
      Price.RowProduct (inside (spinGraph S) (spinRadius S) m) (outside (spinGraph S) (spinRadius S) M)
        (Price.test (spinGraph S) (Modified.profile (varied β u (X ∪ W)) S) a
          (masked S (X ∪ W) a (star β)))
        (Price.test (spinGraph S) (Modified.profile (varied β u X) S) a (masked S X a (star β)))
        (Price.test (spinGraph S) (Modified.profile (varied β β W) S) z (masked S W z (star β))) δ := by
  filter_upwards [q] with S hS u X W a z hu hx hw hm ha hz F H hF hH bf bh
  have hi (e) (he : inside (spinGraph S) (spinRadius S) m e) : insideCut S 0 m e := by
    simpa only [insideCut,radiusAt,sub_zero] using not_lt.mp (not_or.mp he).1
  have ho (e) (he : outside (spinGraph S) (spinRadius S) M e) : outsideCut S 0 M e := by
    simpa only [outsideCut,radiusAt,sub_zero] using not_lt.mp (not_or.mp he).1
  have hp : PairObserves (insideCut S 0 m) (outsideCut S 0 M)
      (fun r l => F r * H l) :=
    fun r l r' l' hr hl => congrArg₂ (· * ·)
      (hF r r' (fun e he => hr _ (hi e he))) (hH l l' (fun e he => hl _ (ho e he)))
  have hq := hS _ _ _ _ _ ((varied_changes hβ hu hx hw hm).finite S)
    a z (by simpa [radiusAt] using ha) (by simpa [radiusAt] using hz)
    1 (fun _ r l => F r * H l) (fun _ => hp) zero_le_one (fun _ r l => by
      rw [abs_mul]
      exact mul_le_one₀ (bf.abs _) (abs_nonneg _) (bh.abs _))
  simp only [one_mul,terminalObserve_const_mul] at hq
  have he (w : ℝ) : terminalObserve (spinGraph S) (Modified.profile (varied β u X) S)
      {x : S | x.val ∈ X} a (fun _ => (chi β)⁻¹) (fun _ r => F r * w) =
      terminalObserve (spinGraph S) (Modified.profile (varied β u X) S)
        {x : S | x.val ∈ X} a (fun _ => (chi β)⁻¹) (fun _ => F) * w := by
    rw [mul_comm _ w,← terminalObserve_const_mul]
    simp only [mul_comm w]
  rw [he] at hq
  simp only [Charges.masked,Charges.star,one_div,Price.test_terminal]
  exact hq

/-- The finite threshold covers all masks, all values of u and
every allowed displacement of the exterior roots. -/
theorem factor_at (hβ : 0 ≤ β) (hs : Summable (G β)) (hδ : 0 ≤ δ)
    (q : Grid.Comparison β 0 (fun _ => (chi β)⁻¹) m m M δ) :
    ∀ᶠ S : Finset Site in atTop, ∀ {u : ℝ} {X W : Set Site} {a b a' b' : S} {C : Cut} {d : ℕ},
      u ∈ Set.Icc 0 β → (∀ x ∈ X, maxRadius x < m) → (∀ x ∈ W, M+1 < maxRadius x) →
      1 ≤ m → d ≤ m → M < C.m →
      spinRadius S a ≤ m → spinRadius S b ≤ m → spinRadius S a' ≤ m → spinRadius S b' ≤ m →
      |Price.restricted (spinGraph S) (Modified.profile (varied β u (X ∪ W)) S) a b
           (masked S (X ∪ W) a (star β)) (masked S (X ∪ W) b (star β)) (spinRadius S) d C -
        Price.localJ (spinGraph S) (Modified.profile (varied β u X) S) a b
           (masked S X a (star β)) (masked S X b (star β)) (spinRadius S) d *
             exterior S β W a' b' C| ≤ 2*δ := by
  filter_upwards [arm_products hβ q] with S hS u X W a b a' b' C d hu hx hw hm hd hM ha hb ha' hb'
  exact Price.restricted_factor
    (Modified.profile_nonneg (varied_nonneg hβ hu.1 _) _)
    (Modified.profile_nonneg (varied_nonneg hβ hu.1 _) _)
    (Modified.profile_nonneg (varied_nonneg hβ hβ _) _)
    (masked_star_nonneg hβ hs _ _) (masked_star_nonneg hβ hs _ _)
    (masked_star_nonneg hβ hs _ _) (masked_star_nonneg hβ hs _ _)
    (masked_star hβ hs hu _ _) (masked_star hβ hs hu _ _)
    (masked_star hβ hs hu _ _) (masked_star hβ hs ⟨hβ,le_rfl⟩ _ _) hδ
    (hS hu hx hw hm ha ha') (hS hu hx hw hm hb hb') hd hM

/-- Fixed offsets for the wide-window disconnection comparison.
The grid itself lies between the offsets 340 and 335. -/
theorem deep_factor (P : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
    ∀ᶠ S : Finset Site in atTop, ∀ {u : ℝ} {X W : Set Site} {a b a' b' : S} {C : Cut} {d : ℕ},
      let β := betaC-s
      u ∈ Set.Icc 0 β → (∀ x ∈ X, maxRadius x ≤ radius 385 t) →
      (∀ x ∈ W, radius 330 t < maxRadius x) → d ≤ radius 395 t → radius 320 t ≤ C.m →
      spinRadius S a ≤ radius 350 t → spinRadius S b ≤ radius 350 t →
      spinRadius S a' ≤ radius 350 t → spinRadius S b' ≤ radius 350 t →
      |Price.restricted (spinGraph S) (Modified.profile (varied β u (X ∪ W)) S) a b
           (masked S (X ∪ W) a (star β)) (masked S (X ∪ W) b (star β)) (spinRadius S) d C -
        Price.localJ (spinGraph S) (Modified.profile (varied β u X) S) a b
           (masked S X a (star β)) (masked S X b (star β)) (spinRadius S) d *
             exterior S β W a' b' C| ≤ 2*(1/T t^P) := by
  filter_upwards [PalmEstimate.CutoffRange.eventually,
    deep_comparison (a := 335) (b := 340) (by norm_num) (by norm_num) P,
    radius_bounds (a := 340) (by norm_num),
    Temperature.radius_lt (a := 340) (b := 385) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 330) (b := 335) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 340) (b := 395) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 320) (b := 335) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 340) (b := 350) (by norm_num) (by norm_num)]
      with t ht hq hm hi ho h₁ h₂ h₃ s hs hst
  have hβ := sub_nonneg.mpr (hst.trans ht.2.1.le)
  have hG := summable_of_lt_betaC hβ (sub_lt_self _ hs)
  filter_upwards [factor_at hβ hG (by have := ht.pos; positivity : 0 ≤ 1/T t^P)
      (hq s hs hst 0)] with S hS u X W a b a' b' C d
  intro β hu hx hw hd hM ha hb ha' hb'
  exact hS hu (fun _ he => (hx _ he).trans_lt hi) (fun _ he => lt_of_le_of_lt ho (hw _ he))
    ((by decide : 1 ≤ 2).trans hm.1) (hd.trans h₁.le) (h₂.trans_le hM)
    (ha.trans h₃.le) (hb.trans h₃.le) (ha'.trans h₃.le) (hb'.trans h₃.le)

end
end IsingLattice.Gest
