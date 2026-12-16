import Ising4D.formal.GridArithmetic

/-!
# Uniformity in temperature on the full lattice

An explicit cutoff ensures both a pointwise lower bound and a
sufficiently small probability for a nearby terminal. The only
additional spin hypothesis for this construction is DP13.
-/

namespace IsingLattice.Grid

noncomputable section

open Real Filter Thermal
open scoped Classical Topology

def criticalIR : ℝ := PalmEstimate.pointCost Sliding.constant

theorem criticalIR_large : 1 ≤ criticalIR := Sliding.infrared.one_le critical_point_bounds.1.le

theorem criticalIR_pos : 0 < criticalIR := zero_lt_one.trans_le criticalIR_large

def Cutoff (t : ℝ) (M : ℕ) : Prop :=
  3856 * criticalIR * (32 * ((M:ℝ)+1))^2 * t < 1

/-- The numerical spin assumptions used to choose the two meshes. -/
structure Ceiling (c : ℝ) (m₀ : ℕ) : Prop where
  positive : 0 < c
  start : 1 ≤ m₀
  ready : ∀ a b : ℕ, m₀ ≤ a → 32*a ≤ b → GapScale betaC 2 criticalIR a b
  coarse : ∀ t : ℝ, 0 < t → t ≤ betaC/2 → ∀ M : ℕ, Cutoff t M →
    CoarseSpin (betaC-t) c M

variable {n₀ m₀ m n M D k K : ℕ} {b c t : ℝ}

theorem ceiling_of_dp (hd : DP13 n₀ b) (h₀ : 1 ≤ n₀) (hb : 0 < b) :
    ∃ (c : ℝ) (m₀ : ℕ), Ceiling c m₀ := by
  obtain ⟨c,hc,_,hs⟩ := hd.coarse h₀ hb Sliding.infrared
  obtain ⟨_,hA⟩ := hd.envelope_of_ir h₀ hb Sliding.infrared
  obtain ⟨m₀,hm⟩ := uniform_gapScale hA Sliding.infrared criticalIR_pos.le
  exact ⟨c,max 1 m₀,hc,le_max_left _ _,fun x y h => hm x y ((le_max_right _ _).trans h),hs⟩

theorem Cutoff.restrict (h : Cutoff t M) (ht : 0 ≤ t) (hm : m ≤ M) : Cutoff t m := by
  have hc := criticalIR_pos
  unfold Cutoff at *
  apply lt_of_le_of_lt _ h
  gcongr

theorem Cutoff.row (h : Cutoff t M) (ht : 0 < t) (ht' : t ≤ betaC/2) :
    (M:ℝ)^2 ≤ chi (betaC-t) := by
  have hβ := critical_point_bounds.1
  apply le_trans _ (chi_lower ht (by linarith only [ht',hβ]))
  apply (le_div_iff₀ (by positivity)).mpr
  unfold Cutoff at h
  have hm : 8*(M:ℝ)^2 ≤ 3856*(32*((M:ℝ)+1))^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hc := mul_le_mul_of_nonneg_right criticalIR_large
    (show 0 ≤ 3856*(32*((M:ℝ)+1))^2 by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right hm ht.le,mul_le_mul_of_nonneg_right hc ht.le]

theorem Cutoff.near (h : Cutoff t M) (ht : 0 < t) (ht' : t ≤ betaC/2) :
    (chi (betaC-t))⁻¹ * (M:ℝ)^2 ≤ 1 := by
  have hp := zero_lt_one.trans_le
    (chi_ge_one (by linarith : 0 ≤ betaC-t)
      (summable_of_lt_betaC (by linarith) (sub_lt_self _ ht)))
  rw [inv_mul_le_iff₀ hp,mul_one]
  exact h.row ht ht'

theorem room_eq (D m k : ℕ) :
    D^2 * level D (level D m k) k = D^(8*k+2)*m := by
  unfold level
  rw [← mul_assoc,← mul_assoc,← pow_mul,← pow_add,← pow_add,
    show 2+4*k+4*k = 8*k+2 by omega]

theorem Ceiling.meshes (s : Ceiling c m₀) (ht : 0 < t) (ht' : t ≤ betaC/2) (hM : Cutoff t M)
    (hm : m₀ ≤ m) (hD : 32 ≤ D) (hk : 0 < k)
    (hroom : D^(8*k+2)*m ≤ M)
    (hsep : Separation D M) (hwidth : 328 * criticalIR ≤ c * D) :
    Mesh (betaC-t) 2 criticalIR c D m M k ∧
    Mesh (betaC-t) 2 criticalIR c D (level D m k) M k := by
  have hγ : betaC-t ∈ Set.Icc 0 betaC := ⟨by linarith,sub_le_self _ ht.le⟩
  have hc := s.coarse t ht ht' M hM
  have hn := hm.trans (level_lower hsep.positive m k)
  rw [← room_eq] at hroom
  have hu := (Nat.mul_le_mul_left (D^2) (level_lower hsep.positive (level D m k) k)).trans hroom
  exact ⟨⟨hγ,s.start.trans hm,hD,hk,hu,hsep.log_le,hwidth,s.positive,hc,
      fun x y hx => s.ready x y (hm.trans hx)⟩,
    ⟨hγ,s.start.trans hn,hD,hk,hroom,hsep.log_le,hwidth,s.positive,hc,
      fun x y hx => s.ready x y (hn.trans hx)⟩⟩

theorem Ceiling.eventual_meshes (s : Ceiling c m₀) :
    ∀ᶠ K : ℕ in atTop, ∀ {t : ℝ} {m M : ℕ}, 0 < t → t ≤ betaC/2 → Cutoff t M →
      m₀ ≤ m → (2^K)^(8*K^3+2)*m ≤ M → Separation (2^K) M →
      Mesh (betaC-t) 2 criticalIR c (2^K) m M (K^3) ∧
      Mesh (betaC-t) 2 criticalIR c (2^K) (level (2^K) m (K^3)) M (K^3) := by
  have h₀ := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [h₀.eventually (eventually_ge_atTop (328*criticalIR/c)),
    eventually_ge_atTop 5] with K hK hk t m M ht ht' hM hm hr hs
  have hD : 32 ≤ (2:ℕ)^K :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hpos : 0 < K := by omega
  apply s.meshes ht ht' hM hm hD (by positivity) hr hs
  rw [mul_comm c]
  apply (div_le_iff₀ s.positive).mp
  push_cast
  exact hK

/-- A single parameter K gives the number of bands, cap, moment order
and geometric separations. All these choices are independent of t
and of the modifications to the couplings. -/
theorem Ceiling.compare (s : Ceiling c m₀) (P : ℝ) :
    ∀ᶠ K : ℕ in atTop,
      ∀ {t : ℝ} {m M : ℕ} {o : Site} {H : ℝ} {h : Site → ℝ},
      0 < t → t ≤ betaC/2 → Cutoff t M → m₀ ≤ m →
      (2^K)^(8*K^3+2)*m ≤ M → Separation (2^K) M →
      (chi (betaC-t))⁻¹ ≤ H → H*(M:ℝ)^2 ≤ P →
      UniformTerminal (betaC-t) o (level (2^K) (level (2^K) m (K^3)) (K^3))
        h H (decay K/2) →
      Comparison (betaC-t) o h m (level (2^K) m (K^3)) M (discount K) := by
  filter_upwards [s.eventual_meshes,eventual_comparison (by norm_num : (0:ℝ) ≤ 2)
    criticalIR_pos.le s.positive P] with K hu hv t m M o H h ht ht' hM hm hr hs hH hP t'
  obtain ⟨u,v⟩ := hu ht ht' hM hm hr hs
  exact hv u v le_rfl hs (summable_of_lt_betaC u.temperature.1 (sub_lt_self _ ht)) hH hP t'

theorem Ceiling.ordinary (s : Ceiling c m₀) :
    ∀ᶠ K : ℕ in atTop, ∀ {t : ℝ} {m M : ℕ} (o : Site),
      0 < t → t ≤ betaC/2 → Cutoff t M → m₀ ≤ m →
      (2^K)^(8*K^3+2)*m ≤ M → Separation (2^K) M →
      Comparison (betaC-t) o (fun _ => (chi (betaC-t))⁻¹)
        m (level (2^K) m (K^3)) M (discount K) := by
  filter_upwards [s.compare 1] with K hK t m M o ht ht' hM hm hr hs
  have hγ := (show 0 ≤ betaC - t by linarith)
  have hG := summable_of_lt_betaC hγ (sub_lt_self _ ht)
  exact hK ht ht' hM hm hr hs le_rfl (hM.near ht ht')
    (UniformTerminal.constant hγ hG o _ le_rfl (half_pos (decay_pos K)).le)

end
end IsingLattice.Grid
