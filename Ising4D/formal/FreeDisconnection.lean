import Ising4D.formal.Translation
import Ising4D.formal.Cumulant

/-!
# Passing disconnection masses to the free limit

For fixed endpoints the disconnection mass is a polynomial in spin
correlations. In particular we need no presumption that connectivity is
a cylinder event, nor an argument about the fate of distant paths, for
this particular limit. The finite identity is required only once all four
designated marks are in the volume.
-/

namespace IsingLattice
noncomputable section
open CurrentSwitch IsingCurrent Filter
open scoped Topology

theorem finiteCorr_embed (S : Finset Site) (β : ℝ) (A : Bits S) :
    finiteCorr S β (pad (embedSites S) A) =
      correlation (spinGraph S) (fun _ => β) A := by
  rw [finiteCorr_spin, spin_current]

theorem finiteCorr_embed_pair (S : Finset Site) (β : ℝ) (x y : S) :
    finiteCorr S β (pair x.val y.val) = correlation (spinGraph S) (fun _ => β) (pair x y) := by
  have h := finiteCorr_embed S β (pair x y)
  rw [pad_pair] at h
  exact h

theorem finiteCorr_embed_four (S : Finset Site) (β : ℝ) (a x b y : S) :
    finiteCorr S β (pair a.val x.val + pair b.val y.val) =
      correlation (spinGraph S) (fun _ => β) (pair a x + pair b y) := by
  have h := finiteCorr_embed S β (pair a x + pair b y)
  rw [pad_add, pad_pair, pad_pair] at h
  exact h

/-- Polynomial extension to a common set of labels. Outside S this is only
an auxiliary function. Use terminal masks for deleted observations. -/
def finiteJ (S : Finset Site) (β : ℝ) (a x b y : Site) : ℝ :=
  (finiteCorr S β (pair a x) * finiteCorr S β (pair b y) -
   finiteCorr S β (pair a y) * finiteCorr S β (pair b x) +
   (finiteCorr S β (pair a x + pair b y) - finiteCorr S β (pair a b) * finiteCorr S β (pair x y))) / 2

theorem finiteJ_eq (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β) (a x b y : S) :
    finiteJ S β a.val x.val b.val y.val =
      disconnection (spinGraph S) (fun _ => β) a x b y := by
  simp only [finiteJ, finiteCorr_embed_four, finiteCorr_embed_pair]
  have h := interaction_add_disconnection (spinGraph S) (fun _ => β) a x b y
  rw [interaction_eq_cumulant _ _ _ _ _ _ (fun _ => hβ), fourthCumulant] at h
  linarith only [h]

theorem finiteJ_tendsto {β : ℝ} (hβ : 0 ≤ β) (a x b y : Site) :
    Tendsto (fun S => finiteJ S β a x b y) atTop (𝓝 (J β a x b y)) := by
  have h := finiteCorr_tendsto hβ
  exact ((((h _).mul (h _)).sub ((h _).mul (h _))).add
    ((h _).sub ((h _).mul (h _)))).div_const 2

theorem finiteCorr_pair_le (S : Finset Site) {β γ : ℝ}
    (hβ : 0 ≤ β) (hbg : β ≤ γ) (x y : Site) :
    finiteCorr S β (pair x y) ≤ G γ (y-x) := by
  rw [← freeCorr_pair (hβ.trans hbg)]
  exact (finiteCorr_le S hβ _).trans (freeCorr_mono hβ hbg _)

theorem finiteJ_nonneg (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β)
    {a x b y : Site} (ha : a ∈ S) (hx : x ∈ S) (hb : b ∈ S) (hy : y ∈ S) :
    0 ≤ finiteJ S β a x b y := by
  rw [finiteJ_eq S hβ ⟨a,ha⟩ ⟨x,hx⟩ ⟨b,hb⟩ ⟨y,hy⟩]
  exact disconnection_nonneg _ _ _ _ _ _ (fun _ => hβ)

theorem finiteJ_le (S : Finset Site) {β γ : ℝ} (hβ : 0 ≤ β) (hbg : β ≤ γ)
    {a x b y : Site} (ha : a ∈ S) (hx : x ∈ S) (hb : b ∈ S) (hy : y ∈ S) :
    finiteJ S β a x b y ≤ G γ (x-a) * G γ (y-b) := by
  apply le_trans _ (mul_le_mul (finiteCorr_pair_le S hβ hbg a x)
    (finiteCorr_pair_le S hβ hbg b y) (finiteCorr_nonneg S hβ _) (G_nonneg (hβ.trans hbg) _))
  let A : S := ⟨a,ha⟩
  let X : S := ⟨x,hx⟩
  let B : S := ⟨b,hb⟩
  let Y : S := ⟨y,hy⟩
  rw [finiteJ_eq S hβ A X B Y, finiteCorr_embed_pair S β A X, finiteCorr_embed_pair S β B Y,
      ← interaction_add_disconnection]
  exact le_add_of_nonneg_left (interaction_nonneg _ _ _ _ _ _ (fun _ => hβ))

theorem eventually_site (x : Site) : ∀ᶠ S : Finset Site in atTop, x ∈ S := by
  filter_upwards [eventually_ge_atTop ({x} : Finset Site)] with S hS
  exact hS (by simp)

theorem J_nonneg {β : ℝ} (hβ : 0 ≤ β) (a x b y : Site) : 0 ≤ J β a x b y := by
  apply ge_of_tendsto (finiteJ_tendsto hβ a x b y)
  filter_upwards [eventually_site a, eventually_site x, eventually_site b, eventually_site y]
    with S ha hx hb hy
  exact finiteJ_nonneg S hβ ha hx hb hy

theorem J_le {β : ℝ} (hβ : 0 ≤ β) (a x b y : Site) :
    J β a x b y ≤ G β (x-a) * G β (y-b) := by
  apply le_of_tendsto (finiteJ_tendsto hβ a x b y)
  filter_upwards [eventually_site a, eventually_site x, eventually_site b, eventually_site y]
    with S ha hx hb hy
  exact finiteJ_le S hβ le_rfl ha hx hb hy

end
end IsingLattice
