import Ising4D.formal.ChargePrice
import Ising4D.formal.ChargeRestore
import Ising4D.formal.CJNAnnulus

/-!
# Upper local price from annular spin estimates

The original graph has arbitrary holes, including holes beyond the
observation window. A partition comparison restores all exterior
holes with no change to the event. Only the remote row then needs the
annular product comparison. Its exterior root is zero, even when its
inner root is a neighbour. The normalizer G(x) therefore remains the
same throughout.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter IsingCurrent CurrentSwitch ConnectedHit Detector Cylinder Depleted
open scoped Classical Topology

variable {S : Finset Site} {β γ u β₀ B C κ η ε ρ Z : ℝ} {x : Site}
  {d r m m' M R : ℕ}

theorem gap_nonneg (g : GapScale γ B C d r) : 0 ≤ gapError B C d r := by
  have hr := restore_holes g g.top_nonneg le_rfl (Set.left_mem_Icc.mpr g.top_nonneg)
    (∅ : Finset Site) ∅
  exact hr.price_nonneg

/-- The scalar data only involve spin rows and their annular prices.
The two series may depend on the volume and the displacement. They
are chosen before the holes and the incident strength. -/
def PriceProfiles (β : ℝ) (x : Site) (m m' M R : ℕ) (κ η ε ρ Z : ℝ) : Prop :=
  ∀ᶠ S : Finset Site in atTop, ∀ a p : S, l1 a.val ≤ 1 → p.val = 0 →
    ∃ (γ B C γ' B' C' : ℝ) (w : AnnularSeries S 0 m M γ β B C)
      (v : AnnularSeries S 0 m' M γ' β B' C'),
      w.r ≤ R ∧ v.r ≤ R ∧
      SpinProfile w a (remote β x) η ε ∧ SpinProfile w a (star β) η ε ∧
      (∀ i < w.k, ∀ z ∈ (w.b i).sites, SpinProfile v z (remote β x) η ε) ∧
      SpinProfile v p (remote β x) η ε ∧
      SeriesRate w (κ+η) ε ρ Z ∧ SeriesRate v (κ+η) ε ρ Z

def remoteError (β₀ B C : ℝ) (d r : ℕ) (ρ Z : ℝ) : ℝ :=
  gapError B C d r * rootCost β₀ + 121*Z^4*ρ

def trialError (β β₀ B C : ℝ) (d r : ℕ) (ρ Z : ℝ) : ℝ :=
  β * (16*(remoteError β₀ B C d r ρ Z + gapError B C d r))

theorem restore_arm (g : GapScale γ B C d r) (hβ : 0 ≤ β) (hub : β ≤ γ)
    (hu : u ∈ Set.Icc 0 β) (F : Set Site) (a : S) (h : Site → ℝ)
    (hh : ∀ y, 0 ≤ h y) {P : ℝ}
    (hm : amount (spinGraph S) (Modified.profile (varied β u F) S) (masked S F a h) a ∅ ≤ P) :
    Price.Held (spinGraph S) (Modified.profile (varied β u F) S)
      (Modified.profile (varied β u (F ∩ ↑(box r))) S) a
      (masked S F a h) (masked S (F ∩ ↑(box r)) a h) (view S d) (gapError B C d r * P) := by
  have h' (v : S) := hh v.val
  intro v hv H ho hhf
  exact Price.Held.restore (restore_holes g hβ hub hu S F)
    (terminalWeight_nonneg h' _ _) (fun y =>
      terminalWeight_antitone h' a y (fun _ hT => hT.1)) hm hv H ho hhf

theorem trial_profiles (g : GapScale γ B C d r)
    (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hub : β ≤ γ) (hs : Summable (G β))
    (hr : r+1 ≤ m) (hk : 0 < κ) (pr : PriceProfiles β x m m' M R κ η ε ρ Z) :
    ∀ᶠ S : Finset Site in atTop, ∀ F : Set Site, ∀ u ∈ Set.Icc 0 β,
      Trial β u S F (F ∩ ↑(box r)) d x (remoteError β₀ B C d r ρ Z) (gapError B C d r) := by
  have hγ := (h₀.trans_le hβ).le
  have ht := RowTolerance.eventually hγ 0 R (remote_nonneg hγ x) hk
  have ht' := RowTolerance.eventually hγ 0 R (star_nonneg hγ hs) hk
  filter_upwards [pr,ht,ht',eventually_site 0,eventually_site x]
    with D hpr htr hts hp hx F t hu a ha
  let p : D := ⟨0,hp⟩
  obtain ⟨_,_,_,_,_,_,w,v,hw,hv,h1,h2,h3,h4,h5,h6⟩ := hpr a p ha rfl
  let T := F ∩ ↑(box r)
  let j := Modified.profile (varied β t T) D
  have hj : ∀ e, 0 ≤ j e := Modified.profile_nonneg (varied_nonneg hγ hu.1 T) D
  have hprod : Price.ProductGap (spinGraph D) j j (fun _ => β) a p
      (masked D T a (remote β x)) (masked D T a (star β))
      (terminalWeight (fun y : D => remote β x y.val) ∅ p)
      (insideCut D 0 m) (outsideCut D 0 M) (121*Z^4*ρ) := by
    intro c hc H ho hf
    have he := spin_product (varied_ends hγ hu D F hr M) (chain_counts D β) hk.le
      (htr.restrict hw) (hts.restrict hw) (htr.restrict hv) h1 h2 h3 h4 h5 h6 hc H ho hf
    rw [Set.union_empty] at he
    exact he
  have hout : amount (spinGraph D) (fun _ => β)
      (terminalWeight (fun y : D => remote β x y.val) ∅ p) p ∅ ≤ 1 :=
    remote_at_zero hγ hx p rfl
  have hnew : ∀ y, 0 ≤ masked D T a (star β) y :=
    terminalWeight_nonneg (fun y : D => star_nonneg hγ hs y.val) _ _
  have hinner : Price.Held (spinGraph D) j j a
      (masked D T a (remote β x)) (masked D T a (star β)) (insideCut D 0 m)
      (121*Z^4*ρ) := Price.Held.product hprod hj hnew hout
  constructor
  · refine Price.Held.trans (restore_arm g hγ hub hu F a (remote β x) (remote_nonneg hγ x)
      (masked_remote h₀ hβ hu F hx a ha)) ?_
    exact Price.Held.restrict hinner (view_inside D (g.lt.le.trans (by omega)))
  · intro c hc H ho hf
    have hh := restore_arm g hγ hub hu F a (star β) (star_nonneg hγ hs)
      (masked_star hγ hs hu F a) hc H ho hf
    rw [mul_one] at hh
    exact hh

theorem chargeUpper_of_profiles (g : GapScale γ B C d r)
    (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hub : β ≤ γ) (hs : Summable (G β))
    (hx : x ≠ 0) (hr : r+1 ≤ m) (hk : 0 < κ)
    (pr : PriceProfiles β x m m' M R κ η ε ρ Z)
    {τ : ℝ} (he : trialError β β₀ B C d r ρ Z ≤ τ) :
    ChargeUpper β x r (priced β d τ) := by
  refine chargeUpper_of_trial (h₀.le.trans hβ) hs hx (gap_nonneg g) he (fun F _ => ?_)
  exact (trial_profiles g h₀ hβ hub hs hr hk pr).mono fun _ h => h F

end
end IsingLattice.Charges
