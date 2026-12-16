import Ising4D.formal.HitProduct

/-!
# A tested switch retaining the first hit

Normalize the two fixed arms only by their original ambient spin
entries p and q. After the comparison the leading contribution is
q times a local inverse times the unnormalised detector mass. All
comparison errors have both ambient factors p and q.
-/

namespace IsingCurrent.HitProduct

open Finset CurrentSwitch ConnectedHit Simultaneous Ordered HitSquare HitDetector Detector Price
open scoped Classical
noncomputable section

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable {G : Bonds E V} {J : E → ℝ} {a c v : V} {u h k : V → ℝ}
variable {I O : E → Prop} {ε p q : ℝ}

/-- Admissible gap with the *same* finite exterior terminal law.
The fixed normalization p is determined outside this graph. -/
structure Pinned (G : Bonds E V) (J : E → ℝ) (v c : V) (u : V → ℝ)
    (I O : E → Prop) (p ε : ℝ) : Prop where
  pos : 0 < p
  full : correlation G J (pair c v) ≤ p
  gap : ProductGap G J J J v v (pin c p) u (pin c p) (fun e => ¬ I e) O ε

theorem Pinned.row (g : Pinned G J v c u I O p ε) (r : Row G J v u) :
    Row G J v (pin c p) := by
  have h : Reversed G J c v u I p ε :=
    ⟨g.pos,r.bonds,r.nonneg,r.mass,g.full,⟨O,g.gap⟩⟩
  exact ⟨r.bonds,fun x => by have := g.pos; unfold pin; split <;> positivity,h.pin_mass⟩

def lamp (D : Counts E → Prop) (N : Counts E) : ℝ := if D N then 1 else 0

omit [Fintype E] in
theorem lamp_unit (D : Counts E → Prop) (N : Counts E) :
    0 ≤ lamp D N ∧ lamp D N ≤ 1 := by
  unfold lamp
  split <;> norm_num

def throughCluster (G : Bonds E V) (v : V) (I : E → Prop) (F : Set V → ℝ) (N : Counts E) :=
  F (localCluster G N I v)

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem local_reads (G : Bonds E V) (v : V) (I : E → Prop) (F : Set V → ℝ) :
    Observes (fun e => ¬ I e) (throughCluster G v I F) := by
  intro n m h
  exact congrArg F (component_agree G v I n m h)

theorem remote_coupled (G : Bonds E V) (J : E → ℝ) (v : V) (u : V → ℝ)
    (I : E → Prop) (hJ : ∀ e, 0 ≤ J e) (F : Set V → ℝ)
    (hf : ∀ S, 0 ≤ F S ∧ F S ≤ 1) :
    integral (remote G J v u u I) F = coupled G J v u u (throughCluster G v I F) :=
  remote_test G J v u u I F hJ (fun S => (abs_of_nonneg (hf S).1).trans_le (hf S).2)

theorem local_pair_price (r : Row G J v u) (g : Pinned G J v a u I O q ε)
    (D : Counts E → Prop) (s : HitLocal.View V) :
    HitLocal.localPrice (HitLocal.law G J u a v I D) s ≤
      q * (integral (remote G J v u u I) (price s.2.1) + ε) := by
  rw [HitLocal.localPrice,law_coupled G J v a u I D r.bonds g.pos,
    remote_coupled G J v u I r.bonds _ (price_bounds _)]
  exact mul_le_mul_of_nonneg_left
    (coupled_inner r (g.row r) g.gap (throughCluster G v I (price s.2.1))
      (fun _ => price_bounds _ _) (local_reads _ _ _ _)) g.pos.le

theorem detected_coupled (r : Row G J v u) (g : Pinned G J v c u I O p ε)
    (D : Counts E → Prop) :
    HitLocal.detected (HitLocal.law G J u c v I D) =
      p * coupled G J v (pin c p) u (lamp D) := by
  rw [HitLocal.detected,law_coupled G J v c u I D r.bonds g.pos]
  congr 2
  funext N
  simp [HitLocal.lamp,HitLocal.read,lamp]

theorem retained_gap (r : Row G J v u)
    (g : Pinned G J v c u I O p ε) (k : Pinned G J v a u I O q ε)
    (hs : ProductGap G J J J v v u u u (fun e => ¬ I e) O ε) (hε : 0 ≤ ε)
    (D : Counts E → Prop) (hd : Observes O (lamp D)) :
    HitLocal.joint (HitLocal.law G J u c v I D) (HitLocal.law G J u a v I D) ≤
      q * pairInverse (remote G J v u u I) * HitLocal.detected (HitLocal.law G J u c v I D)
        + p*q*(3*ε) := by
  let U := HitLocal.law G J u c v I D
  let H (S : Set V) := integral (remote G J v u u I) (price S)
  have hH (S : Set V) : 0 ≤ H S ∧ H S ≤ 1 :=
    integral_unit (remote_nonneg _ _ _ _ _ _ r.bonds r.nonneg r.nonneg)
      (remote_unit _ _ _ _ _ r.bonds r.nonneg r.mass) (price_bounds S)
  have hh := HitLocal.law_nonneg G J u c v I D r.bonds r.nonneg
  have h₁ : HitLocal.joint U (HitLocal.law G J u a v I D) ≤
      q * ((∑ s, U s * (H s.2.1 * HitLocal.lamp s)) + ε * HitLocal.detected U) := by
    rw [HitLocal.joint,HitLocal.detected,mul_sum,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun s _ => ?_
    refine (mul_le_mul_of_nonneg_left (local_pair_price r k D s)
      (mul_nonneg (hh s) (HitLocal.lamp_nonneg s))).trans_eq ?_
    unfold H U
    ring
  let F := throughCluster G v I H
  have h₂ : (∑ s, U s * (H s.2.1 * HitLocal.lamp s)) =
      p * coupled G J v (pin c p) u (fun n => F n * lamp D n) := by
    unfold U
    rw [law_coupled G J v c u I D r.bonds g.pos]
    congr 2
    funext N
    simp [F,throughCluster,HitLocal.read,HitLocal.lamp,lamp]
  have h₃ := coupled_gap r (g.row r) r g.gap hs hε F (lamp D)
    (fun _ => hH _) (lamp_unit D) (local_reads _ _ _ _) hd
  have h₄ : pairInverse (remote G J v u u I) = coupled G J v u u F :=
    remote_coupled G J v u I r.bonds H hH
  have h₅ := (coupled_unit (g.row r) r (lamp_unit D)).2
  refine h₁.trans ?_
  rw [h₂,detected_coupled r g D,h₄]
  have h₆ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg g.pos.le k.pos.le)
  have h₇ := mul_le_mul_of_nonneg_left h₅ (mul_nonneg (mul_nonneg g.pos.le k.pos.le) hε)
  linarith only [h₆,h₇]

/-- Cost after marking one hit and retaining the other. The two
powers of the terminal denominator are restored before summation. -/
theorem retained_bound (r : Row G J v u) (f : V → ℕ) (K : Set V) (d R : ℕ)
    (hf : Height G f) (hv : f v ≤ d) (hd : d ≤ R) (hK : ∀ y ∈ K, R ≤ f y)
    (g : Pinned G J v c u I O p ε) (k : Pinned G J v a u I O q ε)
    (hs : ProductGap G J J J v v u u u (fun e => ¬ I e) O ε) (hε : 0 ≤ ε)
    (ho : ∀ e, ¬ below G f d e → O e)
    {C τ : ℝ} (hC : 0 ≤ C) (hi : pairInverse (remote G J v u u I) ≤ C)
    (he : sphereCost G f J d R ≤ τ) :
    mark (switched G J u c v) (switched G J u a v) K ≤
      q*C * previous (switched G J u c v) K + p*q*(C*τ + 3*ε) := by
  let D := detects G f d K
  have hD := detects_true G f v K d hf hv (fun y hy => hd.trans (hK y hy))
  have h₁ : Observes O (lamp D) := by
    intro n m h
    simp only [lamp,D,detects_reads G f d K n m (fun e he => h e (ho e he))]
  have h₂ := retained_gap r g k hs hε D h₁
  have h₃ : 0 ≤ HitLocal.detected (HitLocal.law G J u c v I D) := by
    rw [detected_coupled r g D]
    exact mul_nonneg g.pos.le (coupled_unit (g.row r) r (lamp_unit D)).1
  refine (HitLocal.mark_local G J u u c a v I D K hD r.bonds r.nonneg r.nonneg).trans
    (h₂.trans ((add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi k.pos.le) h₃) le_rfl).trans ?_))
  rw [HitLocal.law_event]
  have h₄ := event_bound G f J u c v K d R hf hd hK r.bonds r.nonneg
  have hm : (∑ P, switched G J u c v P) ≤ p := by
    rw [switched_sum]
    exact (mul_le_of_le_one_right (correlation_nonneg G J _ r.bonds) r.mass).trans g.full
  have hn : 0 ≤ sphereCost G f J d R :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h₅ := h₄.trans (add_le_add le_rfl (mul_le_mul he hm
    (sum_nonneg (fun P _ => switched_nonneg G J u c v r.bonds r.nonneg P)) (hn.trans he)))
  refine (add_le_add (mul_le_mul_of_nonneg_left h₅ (mul_nonneg k.pos.le hC)) le_rfl).trans_eq ?_
  ring

end
end IsingCurrent.HitProduct
