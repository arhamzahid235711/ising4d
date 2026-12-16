import Ising4D.formal.PinProductRows
import Ising4D.formal.PinExterior
import Ising4D.formal.PinIdentity

/-!
# Separating an earlier mark from a bounded remote score

The two terminal laws at the mark are one pin and one constant.
Inside the independent product both rows are constant. The exterior
factor still has exactly the original mixed terminal laws.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent Price Detector Trail Ordered Finset
open scoped Classical

variable {S : Finset Site} {z a : S} {β θ B I ξ K ε A : ℝ}
  {r d m M c e R N : ℕ}

theorem mixed_rows (hβ : 0 ≤ β) (hs : Summable (G β)) (z a : S) :
    ArmRows (spinGraph S) (fun _ => β) z (atPin β z a) (palmWeight S β) :=
  ⟨fun _ => hβ,atPin_nonneg hβ z a,weight_nonneg_palm hβ hs,
    pin_amount_one hβ (fun _ => hβ) (fun _ => le_rfl) z a _ le_rfl,palm_row_le S hβ hs z⟩

theorem even_rows (hβ : 0 ≤ β) (hs : Summable (G β)) (z : S) :
    ArmRows (spinGraph S) (fun _ => β) z (palmWeight S β) (palmWeight S β) :=
  ⟨fun _ => hβ,weight_nonneg_palm hβ hs,weight_nonneg_palm hβ hs,
    palm_row_le S hβ hs z,palm_row_le S hβ hs z⟩

theorem miss_pair {h k : S → ℝ} (u : ArmRows (spinGraph S) (fun _ => β) z h k)
    (hp : PathScales θ B I K r m) (ht : β ≤ θ) (hr : r ≤ m)
    (hh : ∀ x, radiusAt S z.val x ≤ 2*m → terminalRow (spinGraph S) (fun _ => β) ∅ x h ≤ A)
    (hk : ∀ x, radiusAt S z.val x ≤ 2*m → terminalRow (spinGraph S) (fun _ => β) ∅ x k ≤ A) :
    tested (spinGraph S) (fun _ => β) z z h k
      (fun n l => Miss (spinGraph S) (n+l) z (radiusAt S z.val) r m) ≤
      A*A*(K*pathProfile r m) := by
  have h₁ : radiusAt S z.val z ≤ r := by simp [radiusAt]
  have h₂ := hp.two hr S z.val (fun _ => β) u.nonneg (fun _ => ht) z h₁ ∅ ∅ h k
    u.first u.second hh hk
  simpa only [tested,ConnectedHit.average,pairEvent,pairMissMass,terminalWeight,
    Set.mem_empty_iff_false,or_self,if_false] using h₂

theorem mixed_capture (hβ : 0 ≤ β) (hs : Summable (G β)) (ht : β ≤ θ)
    (hir : InfraredMajorant β I) (hK : 0 ≤ K) (hξ : 0 < ξ) (hε : 0 ≤ ε)
    (gap : GapScale θ B I c e) (hp : PathScales θ B I K r m)
    (hr : r ≤ m) (hM : M < c) (hR : 4*m ≤ R)
    (hz : z.val = 0) (ha : eligible β ξ R N a.val)
    (hu : productAt β S z (atPin β z a) m M ε)
    (hv : productAt β S z (palmWeight S β) m M ε)
    (f F : Set S → ℝ) (hf : ∀ P, 0 ≤ f P ∧ f P ≤ 1) (hF : ∀ P, 0 ≤ F P ∧ F P ≤ 1)
    (hlocal : ReadsNear (radiusAt S z.val) r f)
    (hfar : ∀ P Q, (∀ v : S, e < maxRadius v.val → (v ∈ P ↔ v ∈ Q)) → F P = F Q) :
    integral (pinVisit β z a) (fun P => f P*F P) ≤
      integral (markedVolume S β z) f * integral (pinVisit β z a) F +
        (pinError I ξ K ε r m + 2*gapError B I c e) := by
  let H := spinGraph S
  let A := fun N => localCluster H N (fun _ => False) z
  let A' := fun N => localCluster H N (above H (spinRadius S) m) z
  let B' := farSet H (spinRadius S) c
  let P := fun N => Miss H N z (radiusAt S z.val) r m
  let Q := surplus H (spinRadius S) z c e
  have u := mixed_rows hβ hs z a
  have v := even_rows hβ hs z
  have he : radiusAt S z.val = spinRadius S := by funext y; simp [hz,radiusAt,spinRadius]
  have h₁ (n) (hn : ¬ P n) : f (A n) = f (A' n) := by
    unfold A A'
    rw [← he]
    exact near_eq H n z _ _ _ f hlocal hn
  have h₂ (n) (hn : ¬ Q n) : F (A n) = F (B' n) := by
    apply hfar
    intro x hx
    have hc : c ≤ e := by have := gap.gap; omega
    exact farSet_agrees H _ (spinRadius_height S) z c e
      (by simp [hz,spinRadius]) hc n hn x hx.le
  have hw (x : S) (_ : radiusAt S z.val x ≤ 2*m) :=
    terminal_cap_palm hβ hs (fun _ => β) (fun _ => hβ) (fun _ => le_rfl) x _ le_rfl
  have hi := zero_le_one.trans (hir.one_le hβ)
  have hw' (x : S) (h : radiusAt S z.val x ≤ 2*m) :
      terminalRow H (fun _ => β) ∅ x (palmWeight S β) ≤ pinRowCap I ξ :=
    (hw x h).trans (le_add_of_nonneg_right (by positivity))
  have h₃ := miss_pair u hp ht hr
    (pin_row_bound hβ hir hξ hR (by rw [hz,sub_zero]; exact ha)) hw'
  have h₄ := miss_pair v hp ht hr hw hw
  have h₅ := surplus_bound gap hβ ht u
  have h₆ := u.covariance v hε hu hv (f := fun n => f (A n)) (g := fun n => F (A n))
    (f' := fun n => f (A' n)) (g' := fun n => F (B' n))
    (fun _ => hf _) (fun _ => hF _) (fun _ => hf _) (fun _ => hF _)
    (close_observes H _ _ _ _) (far_observes H _ hM _) P Q h₁ h₂
    (by unfold pathProfile; positivity : 0 ≤ 1*1*(K*pathProfile r m)) h₃ h₄ h₅
  rw [pinVisit,markedVolume,← remote_whole,total_integral,total_integral,total_integral]
  refine h₆.trans_eq ?_
  congr 1
  unfold pinError
  ring

theorem mixed_covariance (hβ : 0 < β) (hs : Summable (G β)) (ht : β ≤ θ)
    (hir : InfraredMajorant β I) (hK : 0 ≤ K) (hξ : 0 < ξ) (hε : 0 ≤ ε)
    (gap : GapScale θ B I c e) (hp : PathScales θ B I K r m)
    (hr : r ≤ m) (hM : M < c) (hR : 4*m ≤ R)
    (hz : z.val = 0) (ha : eligible β ξ R N a.val)
    (hu : productAt β S z (atPin β z a) m M ε)
    (hv : productAt β S z (palmWeight S β) m M ε)
    (F : Set S → ℝ) (hF : ∀ P, 0 ≤ F P ∧ F P ≤ 1)
    (hfar : ∀ P Q, (∀ v : S, e < maxRadius v.val → (v ∈ P ↔ v ∈ Q)) → F P = F Q) :
    integral (pinVisit β z a) (fun P => localMark β S z d r P * F P) ≤
      markPrice β S z d r * integral (pinVisit β z a) F +
        16*β*(pinError I ξ K ε r m + 2*gapError B I c e) := by
  let f := localMark β S z d r
  have h16 : 0 < 16*β := by positivity
  have hf (P) : 0 ≤ f P / (16*β) ∧ f P / (16*β) ≤ 1 := by
    have hb := localMark_bounds hβ.le hs z d r P
    exact ⟨div_nonneg hb.1 h16.le,(div_le_one h16).mpr hb.2⟩
  have hl : ReadsNear (radiusAt S z.val) r (fun P => f P / (16*β)) :=
    fun P Q h => congrArg (· / (16*β)) (localMark_reads β z d r P Q h)
  have he := mixed_capture hβ.le hs ht hir hK hξ hε gap hp hr hM hR hz ha hu hv _ F hf hF hl hfar
  have hf' (μ g : Set S → ℝ) : integral μ (fun P => g P / (16*β)) = integral μ g / (16*β) := by
    simp only [integral,div_eq_mul_inv,mul_assoc,sum_mul]
  simp_rw [div_mul_eq_mul_div,hf'] at he
  rw [div_le_iff₀ h16,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ h16.ne',mul_comm _ (16*β)] at he
  exact he

end
end IsingLattice.Charges
