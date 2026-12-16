import Ising4D.formal.ProfileTemperature
import Ising4D.formal.SummablePlus
import Ising4D.formal.HitExitRate
import Ising4D.formal.InfraredSum

/-!
# The response of a ferromagnetic profile supported in one box

The upper bound uses the finite-radius bubble at the stronger full
coupling. It remains valid when the full susceptibility is infinite.
The finite ambient set S need not contain the box.
-/

namespace IsingLattice
noncomputable section
open IsingCurrent IsingCurrent.Hellinger CurrentSwitch Finset Real

variable {γ C : ℝ}

/-- Sum the infrared bound over a finite ball at any temperature. -/
theorem InfraredMajorant.finite_bubble (h : InfraredMajorant γ C) (hγ : 0 ≤ γ) (r : ℕ) :
    bubble (G γ) r ≤ bubbleBudget C * (1 + log ((r : ℝ) + 1)) := by
  let n := ⌈log ((r : ℝ)+1) / log 2⌉₊
  have hC := zero_le_one.trans (h.one_le hγ)
  have hl := log_nonneg (show 1 ≤ (r : ℝ)+1 by simp)
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hn : (r : ℝ)+1 ≤ ((2:ℕ)^n : ℕ) := by
    push_cast
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hm : r ≤ 2^n := Nat.cast_le (α := ℝ) |>.mp
    ((le_add_of_nonneg_right zero_le_one).trans hn)
  have hu : (n : ℝ) ≤ log ((r : ℝ)+1) / log 2 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hl h2.le)).le
  have hn' : (n : ℝ) ≤ (1 + 1 / log 2) * (1 + log ((r : ℝ)+1)) := by
    rw [div_eq_mul_inv] at hu
    rw [one_div]
    linarith only [hu, hl, inv_pos.mpr h2]
  apply ((bubble_mono (G γ) hm).trans (h.dyadic hγ n)).trans
  unfold bubbleBudget
  linarith only [mul_le_mul_of_nonneg_left hn' (sq_nonneg C),hl,hC,mul_nonneg hC hl]

namespace Temperature

variable {S : Finset Site} {o : Site} {R : ℕ}

def majorant (S : Finset Site) (γ : ℝ) (a y : S) := G γ (y.val-a.val)

def load (C : ℝ) (R : ℕ) : ℝ := 8 * bubbleBudget C * (1 + log (2*(R:ℝ)+1))

def volume (R : ℕ) : ℝ := 4 * (2 * (R : ℝ) + 1)^4

def SupportedIn (S : Finset Site) (o : Site) (R : ℕ) (u : bonds S → ℝ) : Prop :=
  ∀ e, u e ≠ 0 → maxRadius (e.val.1-o) ≤ R ∧ maxRadius (e.val.2-o) ≤ R

variable {u : bonds S → ℝ}

theorem majorant_le (hg : 0 ≤ γ) (hu : ∀ e, u e ∈ Set.Icc 0 1) (x y : S) :
    correlation (spinGraph S) (profile u γ) (pair x y) ≤ majorant S γ x y :=
  spin_corr_le S _ γ (profile_nonneg _ (fun e => (hu e).1) hg) hg
    (fun e => mul_le_of_le_one_right hg (hu e).2) x y

theorem load_pos (hC : 0 ≤ C) (R : ℕ) : 0 < load C R :=
  mul_pos (mul_pos (by norm_num) (bubbleBudget_pos hC))
    (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg (by
      exact le_add_of_nonneg_left (by positivity))))

theorem volume_pos (R : ℕ) : 0 < volume R := by unfold volume; positivity

theorem SupportedIn.total (hs : SupportedIn S o R u) (hu : ∀ e, u e ∈ Set.Icc 0 1) :
    ∑ e, u e ≤ volume R := by
  let D := (box R).map (shift o)
  let f := fun x => if x ∈ D then (1:ℝ) else 0
  have hn (x : Site) : 0 ≤ f x := by unfold f; split <;> simp
  have hx : ∑ e, u e ≤ ∑ e : bonds S, f e.val.1 := by
    apply sum_le_sum
    intro e _
    by_cases he : u e = 0
    · rw [he]; exact hn _
    · have hm : e.val.1 ∈ D := mem_map.mpr
        ⟨_,maxRadius_le.mp (hs e he).1,show e.val.1-o+o = _ from sub_add_cancel _ _⟩
      simpa only [f, if_pos hm] using (hu e).2
  apply (hx.trans (bond_sum_le S f hn)).trans
  have ht : ∑ x ∈ S, f x ≤ ∑ x ∈ D, f x := by
    rw [← sum_subset (show S ∩ D ⊆ S from inter_subset_left) (show ∀ x ∈ S, x ∉ S ∩ D → f x = 0 by
      intro x hx hx'; exact if_neg (fun hm => hx' (mem_inter.mpr ⟨hx,hm⟩)))]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => hn x)
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  rw [show ∑ x ∈ D, f x = ∑ _x ∈ D, (1:ℝ) from sum_congr rfl (fun _ hx => if_pos hx)]
  simp [D,box_card,volume]

theorem SupportedIn.square (hs : SupportedIn S o R u) (hu : ∀ e, u e ∈ Set.Icc 0 1)
    (γ : ℝ) (x : S) (hx : radiusAt S o x ≤ R) :
    ∑ e, u e * (majorant S γ ((spinGraph S).left e) x ^ 2 +
      majorant S γ ((spinGraph S).right e) x ^ 2) ≤ 8 * bubble (G γ) (2*R) := by
  let i : Site ↪ Site := ⟨fun a => x.val-a,fun _ _ h => sub_right_inj.mp h⟩
  let D := (box (2*R)).map i
  let f := fun a => if a ∈ D then G γ (x.val-a)^2 else 0
  have hn (a : Site) : 0 ≤ f a := by unfold f; split; exact sq_nonneg _; exact le_rfl
  have hD (a : Site) (ha : maxRadius (a-o) ≤ R) : a ∈ D := by
    apply mem_map.mpr
    refine ⟨x.val-a,maxRadius_le.mp ?_,sub_sub_cancel _ _⟩
    have ht := maxRadius_triangle a o x.val
    rw [maxRadius_symm o a] at ht
    unfold radiusAt at hx
    omega
  have ht : ∑ e, u e * (majorant S γ ((spinGraph S).left e) x ^ 2 +
      majorant S γ ((spinGraph S).right e) x ^ 2) ≤
        ∑ e : bonds S, (f e.val.1 + f e.val.2) := by
    apply sum_le_sum
    intro e _
    by_cases he : u e = 0
    · rw [he,zero_mul]
      exact add_nonneg (hn _) (hn _)
    · apply (mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hu e).2).trans_eq
      rw [show f e.val.1 = _ from if_pos (hD _ (hs e he).1),
        show f e.val.2 = _ from if_pos (hD _ (hs e he).2)]
      rfl
  have hb : bonds S ⊆ plusBonds S := by
    intro e he
    exact mem_plusBonds.mpr ⟨(mem_bonds.mp he).2,Or.inl (mem_bonds.mp he).1.1⟩
  apply ht.trans
  rw [sum_coe_sort (bonds S) (fun e => f e.1 + f e.2)]
  apply (sum_le_sum_of_subset_of_nonneg hb (fun e _ _ => add_nonneg (hn e.1) (hn e.2))).trans
  apply (plusBonds_sum_le S D f hn (fun _ hh => if_neg hh)).trans_eq
  rw [show ∑ a ∈ D, f a = ∑ a ∈ D, G γ (x.val-a)^2 from sum_congr rfl (fun _ ha => if_pos ha)]
  unfold D
  rw [sum_map,bubble]
  simp [i]

theorem SupportedIn.response_le (hs : SupportedIn S o R u) (hu : ∀ e, u e ∈ Set.Icc 0 1)
    (hg : 0 ≤ γ) (hIR : InfraredMajorant γ C) (x y : S)
    (hx : radiusAt S o x ≤ R) (hy : radiusAt S o y ≤ R) :
    response (spinGraph S) u (majorant S γ) x y ≤ load C R := by
  let r := majorant S γ
  have h : 2 * response (spinGraph S) u r x y ≤
      8 * bubble (G γ) (2*R) + 8 * bubble (G γ) (2*R) := by
    apply le_trans _ (add_le_add (hs.square hu γ x hx) (hs.square hu γ y hy))
    rw [response, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [mul_left_comm, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hu e).1
    let a := (spinGraph S).left e
    let b := (spinGraph S).right e
    dsimp only [r,a,b]
    nlinarith only [sq_nonneg (r a x - r b y), sq_nonneg (r a y - r b x)]
  have hh := hIR.finite_bubble hg (2*R)
  push_cast at hh
  unfold load
  linarith only [h,hh]

end Temperature
end
end IsingLattice
