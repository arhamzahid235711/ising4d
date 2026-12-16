import Ising4D.formal.Grid

/-!
# The spin profile of the integer bands

All rules, including deterministic marks in later bands, use the
same admissible variation η. Every weighted spin row costs at most
8 times the absolute sliding constant, including repeated labels.
-/

namespace IsingLattice.Grid

noncomputable section

open IsingCurrent CurrentSwitch Finset Real
open scoped Classical

def weightCost (c : ℝ) (R : ℕ) : ℝ :=
  32 / c * (1+(R:ℝ))^2 * log (2+(R:ℝ))

def markCost : ℝ := 8 * Sliding.constant

theorem markCost_pos : 0 < markCost := mul_pos (by norm_num) Sliding.constant_pos

/-- Charge for a band with inner radius x, ending at D^4 x. All
belts in this series end by L. The outer observation is beyond M. -/
def price (B C c T H η : ℝ) (D x L M i p : ℕ) : ℝ :=
  let F := 1+η
  let A := weightCost c (D^3*x)
  let N := D^4*x
  T*F*(1/4:ℝ)^(p+1) + A*(hitExitFactor B C * crossingLog N / (N:ℝ)^2)*F +
    T*(F*gapError B C (D*x) (D^2*x)) +
    4*bandCharge B C F (nearCharge C H N) A markCost x N (D^2*x) +
    (i:ℝ)*gapError B C L M * (markCost*F)

variable {γ B C c T α H η ε : ℝ} {D m M i j k p : ℕ}
variable {S : Finset Site} {o : Site} {a : S} {h : Site → ℝ}

theorem Mesh.ratio (u : Mesh γ B C c D m M k) (ha : radiusAt S o a ≤ m)
    (hη : gradientCost / c / D ≤ η) (hi : i < k) {z : S}
    (hz : z ∈ (window S o γ D m i).sites) :
    |G γ (z.val-a.val) / G γ (z.val-o) - 1| ≤ η := by
  have hu := u.coarse.ratio u.temperature u.positive ((u.mark_upper hi hz).trans u.end_le)
    (by have := u.step; omega : 2 ≤ D) u.logarithm
    ((Nat.mul_le_mul_left _ ha).trans (u.mark_lower hz)) hη
  rwa [sub_sub_sub_cancel_right] at hu

theorem Mesh.terminal (u : Mesh γ B C c D m M k)
    (t : UniformTerminal γ o (level D m k) h H η) (hH : 0 ≤ H)
    (hη : gradientCost / c / D ≤ η) (hi : i < k)
    (v : Site → ℝ) (hv : v ∈ laterRules γ o h (window S o γ D m) k (i+1)) :
    UniformTerminal γ o (level D m (i+1)) v H η := by
  rcases hv with rfl | ⟨j,hij,hj,z,hz,rfl⟩
  · exact t.restrict (u.mono hi)
  · apply UniformTerminal.later u.temperature u.positive u.coarse
      ((u.mark_upper hj hz).trans u.end_le) (by have := u.step; omega : 2 ≤ D)
      u.logarithm _ (u.pos _) hη hH
    exact (Nat.mul_le_mul_left _ (u.mono hij)).trans (windowSites_mem.mp hz).1.le

theorem Mesh.weighted (u : Mesh γ B C c D m M k) (ha : radiusAt S o a ≤ m)
    (hi : i < k) (x : S) (hx : x ∈ insert a (window S o γ D m i).sites) :
    ∑ z ∈ (window S o γ D m i).sites, (window S o γ D m i).weight z *
      G γ (z.val-x.val) ≤ markCost := by
  apply (u.spin hi).shifted u.temperature.2 x
  rcases mem_insert.mp hx with rfl | hx
  · exact ha.trans ((level_lower u.large m i).trans ((u.detector i).trans
      ((u.low i).trans (u.high i))))
  · exact (windowSites_mem.mp hx).2

theorem Mesh.profile (u : Mesh γ B C c D m M k)
    (hS : ContainsTranslated S o (level D m k)) (ha : radiusAt S o a ≤ m)
    (hT : 0 < T) (hα : 0 ≤ α) (hα' : α ≤ 1) (hs : α*T ≤ 1)
    (t : UniformTerminal γ o (level D m k) h H η) (hH : 0 ≤ H)
    (hη : gradientCost / c / D ≤ η)
    (hp : 36*((p+1:ℕ):ℝ)^2 * markCost ≤ T) (hε : 0 ≤ ε)
    (hc : ∀ i < k, price B C c T H η D (level D m i) (level D m k) M i p ≤ ε) :
    SpinProfile (u.series hS T α hT hα hα' hs) a h η ε := by
  have hG := gradientCost_pos
  have hD := u.large
  have hc' := u.positive
  have hη' : 0 ≤ η := (by positivity : 0 ≤ gradientCost / c / D).trans hη
  refine ⟨u.count,t.nonneg,hη',hε,fun _ hi _ hz => u.ratio ha hη hi hz,?_⟩
  intro i hi v hv
  change i < k at hi
  obtain ⟨f,hf,he⟩ := u.terminal t hH hη hi v hv
  let b : ChainBand S o a betaC γ B C T (window S o γ D m i) v := {
    geometry := u.geometry hi ha
    f := f
    H := H
    F := 1
    δ := η
    A := weightCost c (D^3*level D m i)
    Q := markCost
    p := p
    terminal := hf
    total := (u.spin hi).total_weight (hS.restrict (u.ceiling hi))
    spins := u.weighted ha hi
    order := hp }
  refine ⟨b,?_,?_⟩
  · have h := hc i hi
    rw [price,← level_succ] at h
    exact h
  · change |f o - 1| + η ≤ η
    simp [he]

end
end IsingLattice.Grid
