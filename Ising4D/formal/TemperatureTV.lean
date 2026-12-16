import Ising4D.formal.TemperatureRate
import Ising4D.formal.GridTerminal

/-!
# Every-power free current temperature comparison

The full stronger-temperature two-point function remains a multiplier
of the error. For the sourceless law take a = y. There is no upper
bound on log(1/t). Y is any intermediate collar above the sources with
t Y² ≤ 1. The estimate is uniform over translated windows and profiles.
-/

namespace IsingLattice.Temperature
noncomputable section
open IsingCurrent IsingCurrent.Hellinger CurrentSwitch Finset Real Filter
open IsingLattice.Cylinder PalmEstimate
open scoped Classical Topology

variable {m R D Y : ℕ} {β γ B C c δ : ℝ}

/-- The signed TV bound includes an arbitrary positive test cap. -/
def TV (β γ : ℝ) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ (o a y : Site), maxRadius (a-o) ≤ m → maxRadius (y-o) ≤ m →
    ∀ (u : Edge → ℝ), (∀ f, u f ∈ Set.Icc 0 1) →
    ∀ (H : Finset Edge), Local H o m →
    ∀ (Z : ℝ), 0 < Z → ∀ F : Counts H → ℝ, (∀ n, |F n| ≤ Z) →
    |Modified.tested (profile u β) H (pair a y) F -
      Modified.tested (profile u γ) H (pair a y) F| ≤ G γ (y-a) * δ * Z

theorem Band.tv (u : Band β γ B C c m R D Y) :
    TV β γ m (totalFactor γ B C c / √(D:ℝ)) := by
  intro o a y ha hy v hv H hH Z hZ F hF
  apply (tested_scaled u.gap hv (u.source o a y ha hy) hH u.nonneg u.le u.top F hZ hF).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u.price_le
    (G_nonneg u.top.le _)) hZ.le

theorem TV.restrict (u : TV β γ m δ) (hg : 0 ≤ γ) {n : ℕ} {δ' : ℝ}
    (hn : n ≤ m) (hd : δ ≤ δ') : TV β γ n δ' := by
  intro o a y ha hy v hv H hH Z hZ F hF
  exact (u o a y (ha.trans hn) (hy.trans hn) v hv H (fun f h => (hH f h).trans hn)
    Z hZ F hF).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (G_nonneg hg _)) hZ.le)

theorem dilation_bound {P U : ℝ} (hP : 0 ≤ P) (hJ : 1 ≤ log Y) (hU : U ≤ log Y)
    (hD : 1 ≤ D) (h : log (2+(Y:ℝ))^(max 16 ((P+1)*2)) ≤ (D:ℝ)) :
    U / √(D:ℝ) ≤ 1 / (log Y)^P := by
  have hy : 0 < (Y:ℝ) := by
    by_contra! hh
    have he := hh.antisymm (Nat.cast_nonneg _)
    norm_num [he] at hJ
  have hj := zero_lt_one.trans_le hJ
  have hx := log_le_log hy (le_add_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num))
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  apply (div_le_div_iff₀ (sqrt_pos_of_pos hd) (rpow_pos_of_pos hj P)).mpr
  rw [one_mul]
  apply (mul_le_mul_of_nonneg_right hU (rpow_nonneg hj.le P)).trans
  rw [mul_comm,← rpow_add_one hj.ne']
  apply le_sqrt_of_sq_le
  rw [← rpow_mul_natCast hj.le]
  push_cast
  exact ((rpow_le_rpow hj.le hx (by positivity)).trans
    (rpow_le_rpow_of_exponent_le (hJ.trans hx) (le_max_right _ _))).trans h

theorem room_bounds {K : ℕ} (hK : 5 ≤ K) (hd : D = 2^K)
    (h : D^(8*K^3+2)*m ≤ Y) :
    let R := D*(2*m)
    32*m ≤ R ∧ 2*R ≤ Y ∧ D*R ≤ Y := by
  have hl : 32 ≤ D := hd ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hK
  have hu : D^3*m ≤ Y := by
    apply le_trans _ h
    have he := Nat.pow_le_pow_left hK 3
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have h₂ : D*(D*(2*m)) ≤ Y := by
    apply le_trans _ hu
    rw [show D*(D*(2*m)) = D^2 * 2 * m by ring, pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  exact ⟨(Nat.mul_le_mul_right m hl).trans (Nat.mul_le_mul_left _ (by omega)),
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ D)).trans h₂,h₂⟩

/-- One certified collar works in all finite volumes and at the free limit. -/
def Certified (β γ : ℝ) (m : ℕ) (δ : ℝ) : Prop :=
  ∃ (B C c : ℝ) (n R D Y : ℕ), m ≤ n ∧ Band β γ B C c n R D Y ∧
    totalFactor γ B C c / √(D:ℝ) ≤ δ

theorem Certified.tv (h : Certified β γ m δ) : TV β γ m δ := by
  obtain ⟨_,_,_,_,_,_,_,hm,u,hp⟩ := h
  exact u.tv.restrict u.top.le hm hp

theorem certified_gap {A ε P : ℝ} (hA : 0 < A) (hε : 0 < ε) (hP : 0 ≤ P) :
    ∃ J₀ : ℝ, ∀ {m Y : ℕ} {t : ℝ}, 0 ≤ t → t ≤ betaC → t*(Y:ℝ)^2 ≤ 1 →
      1 ≤ m → m < Y → J₀ ≤ log Y → (log Y)^ε ≤ A * logGap m Y →
      Certified (betaC-t) betaC m (1 / (log Y)^P) := by
  obtain ⟨c,hc,hcoarse,_⟩ := dp_lattice.coarse dpStart_pos dpConstant_pos Sliding.infrared
  obtain ⟨_,m₀,hc'⟩ := Grid.lattice_ceiling
  obtain ⟨J₀,hJ⟩ := Grid.fit hA hε (le_max_left 16 ((P+1)*2)) 0 m₀
  let U := totalFactor betaC 2 Grid.criticalIR c
  refine ⟨max J₀ (max 1 U),?_⟩
  intro m Y t ht hβ htY hm hmY hj hgap
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hj
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  let K := Grid.order (logGap m Y)
  let D := 2^K
  let n := max m m₀
  let R := D*(2*n)
  obtain ⟨_,hk,_,hr,hs,hp,_⟩ := hJ hm hmY h₁ hgap
  obtain ⟨hl,hu,hv⟩ := room_bounds hk rfl hr
  have hu' : Band (betaC-t) betaC 2 Grid.criticalIR c n R D Y :=
    ⟨critical_point_bounds.1,sub_nonneg.mpr hβ,sub_le_self _ ht,
      hc'.ready n R (le_max_right _ _) hl,hcoarse _,hc,hs,le_rfl,hu,hv,
      by simpa only [sub_sub_cancel] using htY⟩
  exact ⟨_,_,_,_,_,_,_,le_max_left _ _,hu',dilation_bound hP h₃ h₄ hs.positive hp⟩

/-- Lemma tempTV with no conditional Ising input. A fixed power of log Y
can multiply the tests by increasing P by that power. -/
theorem tempTV {A ε P : ℝ} (hA : 0 < A) (hε : 0 < ε) (hP : 0 ≤ P) :
    ∃ J₀ : ℝ, ∀ {m Y : ℕ} {t : ℝ}, 0 ≤ t → t ≤ betaC → t*(Y:ℝ)^2 ≤ 1 →
      1 ≤ m → m < Y → J₀ ≤ log Y → (log Y)^ε ≤ A * logGap m Y →
      TV (betaC-t) betaC m (1 / (log Y)^P) := by
  obtain ⟨J₀,hJ⟩ := certified_gap hA hε hP
  exact ⟨J₀,fun ht hβ htY hm hmY hj hgap => (hJ ht hβ htY hm hmY hj hgap).tv⟩

end
end IsingLattice.Temperature
