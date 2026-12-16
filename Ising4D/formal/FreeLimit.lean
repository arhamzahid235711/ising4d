import Ising4D.formal.FreeGraph
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Free thermodynamic limits and lattice susceptibility

Take the supremum over all finite sets of sites before summing over the
terminal. Monotonicity and the bound by one identify it with a limit along
the directed set and along boxes. The extended sum is the susceptibility
without a summability assumption. Its real representative is intended only
on the summable region.
-/

namespace IsingLattice
noncomputable section
open CurrentSwitch IsingCurrent Finset Filter
open scoped Topology ENNReal

def freeCorr (β : ℝ) (A : Bits Site) : ℝ := ⨆ S : Finset Site, finiteCorr S β A

def G (β : ℝ) (x : Site) : ℝ := freeCorr β (pair 0 x)

def susceptibility (β : ℝ) : ℝ≥0∞ := ∑' x, ENNReal.ofReal (G β x)

def chi (β : ℝ) : ℝ := ∑' x, G β x

/-- Disconnection *mass* in spin coordinates. The finite-volume identification
with the tested pair of currents will justify the use of this formula. -/
def J (β : ℝ) (a x b y : Site) : ℝ :=
  (freeCorr β (pair a x) * freeCorr β (pair b y) -
   freeCorr β (pair a y) * freeCorr β (pair b x) +
   (freeCorr β (pair a x + pair b y) - freeCorr β (pair a b) * freeCorr β (pair x y))) / 2

theorem finiteCorr_bdd {β : ℝ} (hβ : 0 ≤ β) (A : Bits Site) :
    BddAbove (Set.range fun S => finiteCorr S β A) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨S,rfl⟩
  exact finiteCorr_le_one S hβ A

theorem finiteCorr_le (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β) (A : Bits Site) :
    finiteCorr S β A ≤ freeCorr β A := le_ciSup (finiteCorr_bdd hβ A) S

theorem freeCorr_nonneg {β : ℝ} (hβ : 0 ≤ β) (A : Bits Site) :
    0 ≤ freeCorr β A := (finiteCorr_nonneg ∅ hβ A).trans (finiteCorr_le ∅ hβ A)

theorem freeCorr_le_one {β : ℝ} (hβ : 0 ≤ β) (A : Bits Site) :
    freeCorr β A ≤ 1 := ciSup_le fun S => finiteCorr_le_one S hβ A

theorem freeCorr_zero {β : ℝ} (hβ : 0 ≤ β) : freeCorr β 0 = 1 := by
  apply le_antisymm (freeCorr_le_one hβ 0)
  exact (finiteCorr_zero ∅ hβ).symm.le.trans (finiteCorr_le ∅ hβ 0)

theorem freeCorr_mono {β γ : ℝ} (hβ : 0 ≤ β) (hbg : β ≤ γ) (A : Bits Site) :
    freeCorr β A ≤ freeCorr γ A := by
  apply ciSup_le
  intro S
  exact (finiteCorr_mono (Subset.refl S) hβ hbg A).trans (finiteCorr_le S (hβ.trans hbg) A)

theorem finiteCorr_tendsto {β : ℝ} (hβ : 0 ≤ β) (A : Bits Site) :
    Tendsto (fun S => finiteCorr S β A) atTop (𝓝 (freeCorr β A)) :=
  tendsto_atTop_ciSup (fun _ _ h => finiteCorr_mono h hβ le_rfl A) (finiteCorr_bdd hβ A)

theorem tendsto_box : Tendsto box atTop atTop := by
  apply tendsto_atTop.2
  intro S
  filter_upwards [eventually_ge_atTop (S.sup l1)] with r hr
  intro x hx
  exact box_mono ((le_sup hx).trans hr) (self_mem_box x)

theorem boxCorr_tendsto {β : ℝ} (hβ : 0 ≤ β) (A : Bits Site) :
    Tendsto (fun r => finiteCorr (box r) β A) atTop (𝓝 (freeCorr β A)) :=
  (finiteCorr_tendsto hβ A).comp tendsto_box

theorem G_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : Site) : 0 ≤ G β x :=
  freeCorr_nonneg hβ _

theorem G_le_one {β : ℝ} (hβ : 0 ≤ β) (x : Site) : G β x ≤ 1 :=
  freeCorr_le_one hβ _

theorem G_zero {β : ℝ} (hβ : 0 ≤ β) : G β 0 = 1 := by
  rw [G, pair_self, freeCorr_zero hβ]

theorem G_mono {β γ : ℝ} (hβ : 0 ≤ β) (hbg : β ≤ γ) (x : Site) :
    G β x ≤ G γ x := freeCorr_mono hβ hbg _

/-- Finite spin observables with explicitly surviving terminals. -/
def spinPair (S : Finset Site) (β : ℝ) (x y : Site) : ℝ :=
  if h : x ∈ S ∧ y ∈ S then spinExpectation (spinGraph S) (fun _ => β)
    (fun σ => sign (σ ⟨x,h.1⟩) * sign (σ ⟨y,h.2⟩)) else 0

theorem spinPair_eq {S : Finset Site} (β : ℝ) {x y : Site}
    (hx : x ∈ S) (hy : y ∈ S) :
    spinPair S β x y = finiteCorr S β (pair x y) := by
  rw [spinPair, dif_pos (And.intro hx hy)]
  exact (twoPoint_spin S β ⟨x,hx⟩ ⟨y,hy⟩).symm

theorem spinPair_tendsto {β : ℝ} (hβ : 0 ≤ β) (x y : Site) :
    Tendsto (fun S => spinPair S β x y) atTop (𝓝 (freeCorr β (pair x y))) := by
  apply (finiteCorr_tendsto hβ _).congr'
  filter_upwards [eventually_ge_atTop ({x,y} : Finset Site)] with S hS
  exact (spinPair_eq β (hS (by simp : x ∈ ({x,y} : Finset Site)))
    (hS (by simp : y ∈ ({x,y} : Finset Site)))).symm

theorem G_spin_limit {β : ℝ} (hβ : 0 ≤ β) (x : Site) :
    Tendsto (fun r => spinPair (box r) β 0 x) atTop (𝓝 (G β x)) :=
  (spinPair_tendsto hβ 0 x).comp tendsto_box

theorem susceptibility_eq {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) :
    susceptibility β = ENNReal.ofReal (chi β) :=
  (ENNReal.ofReal_tsum_of_nonneg (G_nonneg hβ) hs).symm

theorem chi_ge_one {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) : 1 ≤ chi β :=
  (G_zero hβ).symm.le.trans (hs.le_tsum 0 (fun i _ => G_nonneg hβ i))

theorem summable_G_mono {β γ : ℝ} (hβ : 0 ≤ β) (hbg : β ≤ γ) (hs : Summable (G γ)) :
    Summable (G β) := Summable.of_nonneg_of_le (G_nonneg hβ) (G_mono hβ hbg) hs

theorem chi_mono {β γ : ℝ} (hβ : 0 ≤ β) (hbg : β ≤ γ) (hs : Summable (G γ)) :
    chi β ≤ chi γ := (summable_G_mono hβ hbg hs).tsum_le_tsum (G_mono hβ hbg) hs

end
end IsingLattice
