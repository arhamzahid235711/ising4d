import Ising4D.formal.PinVisitPeel
import Ising4D.formal.HitRetained

/-!
# The two switched legs at a pinned remote visit

The star arm needs one inner comparison and the fixed arm needs
two. A small or short fixed displacement may be charged by its raw
two-point weight while the star term keeps the inverse gain.
-/

namespace IsingCurrent.Price

noncomputable section
open CurrentSwitch Finset Ordered HitSquare Detector ConnectedHit Simultaneous HitProduct
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable {G : Bonds E V} {J : E → ℝ} {a v x : V} {h k : V → ℝ}
    {O Y : E → Prop} {p q r ε : ℝ}

theorem two_fixed_inner (u : Row G J v h) (k₁ : Row G J v (pin a p))
    (k₂ : Row G J v (pin x q)) (hε : 0 ≤ ε)
    (g₁ : ProductGap G J J J v v (pin a p) h (pin a p) (fun e => ¬ O e) Y ε)
    (g₂ : ProductGap G J J J v v (pin x q) h (pin x q) (fun e => ¬ O e) Y ε)
    (F : Counts E → ℝ) (hf : ∀ n, 0 ≤ F n ∧ F n ≤ 1)
    (hi : Observes (fun e => ¬ O e) F) :
    coupled G J v (pin a p) (pin x q) F ≤ coupled G J v h h F + 2*ε := by
  have h₁ (n : Counts E) :
      test G J v (pin x q) (fun m => F (n+m)) ≤ test G J v h (fun m => F (n+m)) + ε := by
    have ho : Observes (fun e => ¬ O e) (fun m => F (n+m)) := fun m m' he =>
      hi (n+m) (n+m') (fun e h => by simp [he e h])
    simpa only [one_mul] using
      g₂.inner u.bonds u.nonneg k₂.mass zero_le_one _ ho (fun m => hf (n+m))
  have h₂ := k₁.upper hε (fun n => k₂.unit fun m => hf (n+m))
    (fun n => u.unit fun m => hf (n+m)) h₁
  have h₃ := coupled_inner u k₁ g₁ F hf hi
  exact h₂.trans ((add_le_add h₃ le_rfl).trans_eq (by ring))

theorem fixed_pair_leg (hJ : ∀ e, 0 ≤ J e) (v a x : V) (O : E → Prop)
    (hp : 0 < p) (hq : 0 < q) (F : Set V → ℝ) (hf : ∀ H, 0 ≤ F H ∧ F H ≤ 1) :
    remoteLeg G J a v O F x =
      p*q * coupled G J v (pin a p) (pin x q) (throughCluster G v O F) := by
  unfold throughCluster
  rw [remoteLeg,coupled,test_pin,pair_comm v a,
    test_order G J v (pin x q) J (pair a v) (fun n m => F (localCluster G (n+m) O v))
      hJ (fun _ _ => (abs_of_nonneg (hf _).1).trans_le (hf _).2)]
  simp only [pin,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  field_simp

theorem fixed_pair_le (u : Row G J v h)
    (g : Pinned G J v a h O Y p ε) (k : Pinned G J v x h O Y q ε)
    (hε : 0 ≤ ε) (F : Set V → ℝ) (hf : ∀ H, 0 ≤ F H ∧ F H ≤ 1) :
    remoteLeg G J a v O F x ≤ p*q * (integral (remote G J v h h O) F + 2*ε) := by
  rw [fixed_pair_leg u.bonds v a x O g.pos k.pos F hf,remote_coupled _ _ _ _ _ u.bonds F hf]
  exact mul_le_mul_of_nonneg_left (two_fixed_inner u (g.row u) (k.row u) hε
    g.gap k.gap _ (fun _ => hf _) (local_reads _ _ _ _)) (mul_nonneg g.pos.le k.pos.le)

theorem mixed_pin_bound (u : Row G J v h) (a x : V)
    (g : Pinned G J v a h O Y p ε) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hq : correlation G J (pair v x) ≤ q) (B : Prop)
    (k : B → Pinned G J v x h O Y q ε) :
    let ν := remote G J v h h O
    let F := singleInverse ν
    (∑ y, pin x r y * remoteLeg G J a v O F y) +
    (∑ y, h y * remoteLeg G J a v O F y) ≤
      p * (pairInverse ν + ε +
        if B then q/r * (pairInverse ν + 2*ε) else q/r) := by
  let ν := remote G J v h h O
  let F := singleInverse ν
  have hν := remote_nonneg G J v h h O u.bonds u.nonneg u.nonneg
  have hf (H) : 0 ≤ F H ∧ F H ≤ 1 :=
    integral_unit hν (remote_unit G J v h O u.bonds u.nonneg u.mass) (fun L => price_bounds L H)
  have hm : integral ν F = pairInverse ν :=
    congrArg (integral ν) (funext fun H => congrArg (integral ν) (funext fun L => price_comm L H))
  have hr' : Reversed G J a v h O p ε :=
    ⟨g.pos,u.bonds,u.nonneg,u.mass,g.full,⟨Y,g.gap⟩⟩
  have h₁ := hr'.visit F hf
  rw [show remote G J v h h O = ν from rfl,hm] at h₁
  dsimp only
  rw [mul_add,add_comm]
  refine add_le_add h₁ ?_
  simp only [pin,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  by_cases hB : B
  · rw [if_pos hB]
    have h₂ := fixed_pair_le u g (k hB) hε F hf
    rw [show remote G J v h h O = ν from rfl,hm] at h₂
    exact (mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hr)).trans_eq (by
      dsimp [ν]; ring)
  · rw [if_neg hB]
    have h₂ := (remoteLeg_bounds u.bonds a v O hf x).2.trans
      (mul_le_mul g.full hq (correlation_nonneg _ _ _ u.bonds) g.pos.le)
    exact (mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hr)).trans_eq (by ring)

end
end IsingCurrent.Price
