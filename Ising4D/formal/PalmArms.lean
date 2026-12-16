import Ising4D.formal.PalmCylinder
import Ising4D.formal.PalmSplit

/-!
# Weighted currents in a finite observation window

Each arm samples a terminal and the counts of a current from the root
to that terminal. The mass of the terminal is G/χ. Products of two
and of four independent arms are genuine probability laws. For every
prescribed finite component the exact weight already agrees with its
infinite-volume Palm weight once all incident edges are observed.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {D K : Finset Site}

/-- The terminal remains a random label. -/
abbrev Arm (H : Finset Edge) := Site × Counts H

def armMass (β : ℝ) (o : Site) (H : Finset Edge) (p : Arm H) : ℝ :=
  (1 / chi β) * law β H (pair o p.1) p.2

theorem armMass_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (H : Finset Edge)
    (p : Arm H) : 0 ≤ armMass β o H p := mul_nonneg
  (div_nonneg zero_le_one (zero_le_one.trans (chi_ge_one hβ hs))) (law_bounds hβ _ _ p.2).1

theorem armMass_terminal (hβ : 0 ≤ β) (o : Site) (H : Finset Edge) (x : Site) :
    ∑' q : Counts H, armMass β o H (x,q) = (1 / chi β) * G β (x-o) := by
  simp only [armMass,tsum_mul_left,law_total hβ,freeCorr_pair hβ]

theorem armMass_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (H : Finset Edge) :
    HasSum (armMass β o H) 1 := by
  have ha : Summable (armMass β o H) := by
    refine (summable_prod_of_nonneg (armMass_nonneg hβ hs o H)).mpr ⟨?_,?_⟩
    · exact fun x => (law_summable hβ H (pair o x)).mul_left (1/chi β)
    · simp only [armMass_terminal hβ]
      exact (G_row_summable hs o).mul_left _
  have ht := ha.tsum_prod
  simp only [armMass_terminal hβ,tsum_mul_left,G_row_tsum] at ht
  have hp := zero_lt_one.trans_le (chi_ge_one hβ hs)
  rw [div_mul_cancel₀ _ hp.ne'] at ht
  exact ht ▸ ha.hasSum

def armWeights (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (H : Finset Edge) :
    PalmWeights (Arm H) :=
  ⟨armMass β o H,armMass_nonneg hβ hs o H,armMass_sum hβ hs o H⟩

abbrev Arms (D : Finset Site) := Arm (window D) × Arm (window D)

def armsWeights (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (D : Finset Site) :
    PalmWeights (Arms D) :=
  (armWeights hβ hs o (window D)).prod (armWeights hβ hs o (window D))

theorem arms_test (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (D : Finset Site)
    (f : Counts (window D) → Counts (window D) → ℝ) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    (armsWeights hβ hs o D).avg (fun p => f p.1.2 p.2.2) =
      ∑' a : Site × Site, (1 / chi β) * (1 / chi β) *
        pairTest β (window D) (pair o a.1) (pair o a.2) f := by
  let P := armsWeights hβ hs o D
  let g (p : Arms D) := P.w p * f p.1.2 p.2.2
  let e := Equiv.prodProdProdComm Site Site (Counts (window D)) (Counts (window D))
  have hg : Summable g := P.integrable fun p => hf p.1.2 p.2.2
  change (∑' p, g p) = _
  rw [← e.tsum_eq g]
  refine (hg.comp_injective e.injective).tsum_prod.trans ?_
  refine tsum_congr fun a => ?_
  rw [pairTest_eq_tsum hβ _ _ _ f hf, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  change (1 / chi β * law β (window D) (pair o a.1) p.1) *
      (1 / chi β * law β (window D) (pair o a.2) p.2) * f p.1 p.2 = _
  ring

/-- Component obtained from only the observed counts. -/
def armComponent (D : Finset Site) (o : Site) (p : Arms D) : Finset Site :=
  (insert o D).filter fun z => Joined (windowGraph (window D)) (p.1.2 + p.2.2) o z

theorem armComponent_coe (D : Finset Site) (o : Site) (p : Arms D) :
    (↑(armComponent D o p) : Set Site) =
    cluster (windowGraph (window D)) (p.1.2 + p.2.2) o := by
  ext z
  refine ⟨fun h => (mem_filter.mp h).2, fun hz => mem_filter.mpr ⟨?_,hz⟩⟩
  have hc : ClosedFor (windowGraph (window D)) (p.1.2 + p.2.2)
      (fun _ => False) (· ∈ insert o D) := by
    intro e _ _
    have he := (mem_bonds.mp (mem_window.mp e.property)).1
    exact iff_of_true (mem_insert_of_mem he.1) (mem_insert_of_mem he.2)
  exact (hz _ hc).mp (mem_insert_self _ _)

theorem armComponent_point (hβ : 0 ≤ β) (hs : Summable (G β)) (h : collar K ⊆ D) (o : Site) :
    (armsWeights hβ hs o D).point (armComponent D o) K = palmLaw β o K := by
  have ht := arms_test hβ hs o D _ (componentTest_bound D o K)
  rw [PalmWeights.point]
  trans (armsWeights hβ hs o D).avg (fun p => componentTest D o K p.1.2 p.2.2)
  · congr 1
    funext p
    have he : armComponent D o p = K ↔
        cluster (windowGraph (window D)) (p.1.2 + p.2.2) o = ↑K := by
      rw [← armComponent_coe,coe_inj]
    simp [componentTest,he]
  rw [ht,palmLaw_cylinder hβ h,tsum_eq_sum (s := K ×ˢ K)]
  · exact sum_product K K _
  · intro a ha
    have hz : pairTest β (window D) (pair o a.1) (pair o a.2) (componentTest D o K) = 0 := by
      by_contra hn
      exact ha (mem_product.mpr (component_pairTest_support hβ h hn).2)
    rw [hz,mul_zero]

def palmWeights (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) : PalmWeights (Finset Site) :=
  ⟨palmLaw β o,palmLaw_nonneg hβ o,palmLaw_mass hβ hs o⟩

theorem armComponent_eventual (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (K : Finset Site) :
    ∀ᶠ D : Finset Site in atTop,
      (armsWeights hβ hs o D).point (armComponent D o) K = (palmWeights hβ hs o).w K := by
  filter_upwards [eventually_ge_atTop (collar K)] with D hD
  exact armComponent_point hβ hs hD o

theorem armComponent_limit (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site)
    (F : Finset Site → ℝ) (hf : ∀ K, |F K| ≤ 1) :
    Tendsto (fun D => (armsWeights hβ hs o D).avg (fun p => F (armComponent D o p))) atTop
      (𝓝 (∑' K, palmLaw β o K * F K)) :=
  PalmWeights.avg_tendsto (armsWeights hβ hs o) (fun D => armComponent D o) (palmWeights hβ hs o)
    (armComponent_eventual hβ hs o) F hf

/-- Tensor two independent rooted components, then test their
intersection. The count test is required to be bounded only where
its arguments are nonnegative. -/
theorem countTV_of_palmSplit (hβ : 0 ≤ β) (hs : Summable (G β)) (L r U : ℕ) {δ : ℝ}
    (h : (palmWeights hβ hs 0).Split (fun K => box L ∩ K)
      (fun K => radialBand r U ∩ K) δ) :
    PalmEstimate.CountTV β L r U (δ+δ) := by
  intro F hf
  let P := (palmWeights hβ hs 0).prod (palmWeights hβ hs 0)
  let f (p q : PalmPair) := F (commonSites p).card (commonSites q).card
  have hb (p q : PalmPair) : |f p q| ≤ 1 := hf _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have he (A : Finset Site) (p : PalmPair) :
      (↑(commonSites (A ∩ p.1,A ∩ p.2)).card : ℝ) = commonCount A p := by
    rw [commonCount_card]
    unfold commonSites
    have hp : (A ∩ p.1) ∩ (A ∩ p.2) = A ∩ (p.1 ∩ p.2) := by
      ext x
      simp only [mem_inter]
      tauto
    rw [hp]
  have hp := h.prod h f hb
  simp only [f,he] at hp
  have ha := P.avg_prod P (F := fun p =>
      F (commonCount (box L) p.1) (commonCount (radialBand r U) p.2))
    (fun p => hf _ _ (commonCount_nonneg _ _) (commonCount_nonneg _ _))
  rw [← ha] at hp
  exact hp

end
end IsingLattice.Cylinder
