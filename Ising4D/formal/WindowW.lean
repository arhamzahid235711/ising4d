import Ising4D.formal.WindowMatching
import Ising4D.formal.NarrowW

/-!
# Physical-window estimates for the three local contact prices

Both radii are functions of t, as is the comparison value g(βc−t).
The contact law may have any temperature βc−s in the window.
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

def WindowPrice (C a b t s : ℝ) : Prop :=
  w (betaC-s) (radius b t) (radius a t) ≤ C / B t ∧
  |w (betaC-s) (radius b t) (radius a t) - g (betaC-t)| ≤ C*relative t/B t

theorem WindowPrice.enlarge {a b D : ℝ} (h : WindowPrice C a b t s) (hu : C ≤ D)
    (ht : PriceTime t s) : WindowPrice D a b t s := by
  have hp := ht.valid.pos
  have hb := zero_le_one.trans ht.large
  have hw : 0 ≤ relative t := by unfold relative width; positivity
  exact ⟨h.1.trans (div_le_div_of_nonneg_right hu hb),
    h.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hw) hb)⟩

theorem window_price (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → WindowPrice C a b t s := by
  obtain ⟨K,hK,h⟩ := narrow_w_at ha hab
  exact window_w_both a b ha hab hK.le h

theorem window_prices : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    WindowPrice C 425 430 t s ∧ WindowPrice C 385 395 t s ∧ WindowPrice C 445 455 t s := by
  obtain ⟨C,hC,h⟩ := window_price 425 430 (by norm_num) (by norm_num)
  obtain ⟨D,_,k⟩ := window_price 385 395 (by norm_num) (by norm_num)
  obtain ⟨E,_,l⟩ := window_price 445 455 (by norm_num) (by norm_num)
  have hc : C ≤ max C (max D E) := le_max_left _ _
  have hd : D ≤ max C (max D E) := le_trans (le_max_left _ _) (le_max_right _ _)
  have he : E ≤ max C (max D E) := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨max C (max D E),hC.trans_le hc,?_⟩
  filter_upwards [h,k,l,price_time] with t h₁ h₂ h₃ ht s hs
  exact ⟨(h₁ s hs).enlarge hc (ht s hs),(h₂ s hs).enlarge hd (ht s hs),
    (h₃ s hs).enlarge he (ht s hs)⟩

theorem window_w455 : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    w (betaC-s) (radius 455 t) (radius 445 t) ≤ C/B t := by
  obtain ⟨C,hC,h⟩ := window_prices
  exact ⟨C,hC,h.mono fun _ ht s hs => (ht s hs).2.2.1⟩

theorem window_w430 : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    w (betaC-s) (radius 430 t) (radius 425 t) ≤ C/B t := by
  obtain ⟨C,hC,h⟩ := window_prices
  exact ⟨C,hC,h.mono fun _ ht s hs => (ht s hs).1.1⟩

theorem window_w395 : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    w (betaC-s) (radius 395 t) (radius 385 t) ≤ C/B t ∧
      |w (betaC-s) (radius 395 t) (radius 385 t) - g (betaC-t)| ≤ C*relative t/B t := by
  obtain ⟨C,hC,h⟩ := window_prices
  exact ⟨C,hC,h.mono fun _ ht s hs => (ht s hs).2.1⟩

end
end IsingLattice.Thermal.Physical
