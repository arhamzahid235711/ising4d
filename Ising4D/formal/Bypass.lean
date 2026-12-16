import Ising4D.formal.HitExitRate

/-!
# Crossing in a component disjoint from a root

The crossing may coexist with other crossings, including a connection
through the root. The hypothesis concerns the component containing the
two witnesses. In a supplemented current its segment between the two
marks is neutral in the local annulus. This handles both false positive
markers and single-arm errors after adding a fresh vacuum current.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- In the same total N the two ends are joined to one another and
are disconnected from a. -/
def Bypass (G : Bonds E V) (d : V → ℕ) (m M : ℕ) (a : V) (N : Counts E) : Prop :=
  ∃ u v, d u ≤ m ∧ M ≤ d v ∧ Joined G N u v ∧ ¬ Joined G N a u

theorem bypass_count [Fintype V] (G : Bonds E V) (d : V → ℕ) (m M : ℕ)
    (hd : Detector.Height G d) (hg : 32*m ≤ M)
    (a x : V) (n k : Counts E) (hc : Bypass G d m M a (n+k)) :
    1 ≤ neutralCount G (Detector.belt G d m M)
      (MeetsBoth (heightLevel d (2*m)) (heightLevel d (M/2))) a x a a n k := by
  obtain ⟨u,v,hu,hv,hp,hdis⟩ := hc
  obtain ⟨w,hw,hq⟩ := Detector.hit_upper G d hd (n+k) _ u v (M/2)
    (by omega) (by omega) hp
  obtain ⟨z,hz,hr⟩ := Detector.hit_lower G d hd (n+k) _ w u (2*m)
    (by omega) (by omega) hq.symm
  let I := Detector.belt G d m M
  let P := MeetsBoth (heightLevel d (2*m)) (heightLevel d (M/2))
  let S := localCluster G (n+k) I z
  have hwz : Joins G (n+k) I w z := by
    apply hr.relax
    intro e he
    unfold I Detector.belt Detector.below Detector.above at he
    unfold Detector.below Detector.above
    omega
  have hs : P S := ⟨⟨z, by simp [heightLevel,hz], Joins.refl _ _ _ _⟩,
    ⟨w, by simp [heightLevel,hw], hwz.symm⟩⟩
  have hoff : OffSource G a x S n := by
    right
    rintro ⟨b,hb,hj⟩
    have hzb : Joins G (n+k) I z b := hb
    have hwu : Joined G (n+k) w u := hq.symm.relax fun _ h => h.elim
    have hbw : Joined G (n+k) b w := (hzb.symm.trans hwz.symm).relax fun _ h => h.elim
    exact hdis (((hj.mono le_self_add).trans hbw).trans hwu)
  have hn (T : Set V) (_ : T ∈ univ) :
      0 ≤ if P T then neutralIndicator G I a x a a T n k else 0 := by
    unfold neutralIndicator onTotal
    split_ifs <;> simp
  apply le_trans _ (single_le_sum hn (mem_univ S))
  have ht : LocalComponent G I (n+k) S := ⟨z,rfl⟩
  have hvac : OffSource G a a S k := Or.inl rfl
  simp [hs,neutralIndicator,hoff,hvac,onTotal,ht]

/-- A zero extension can neither break the crossing nor merge the
witnesses with the root. -/
theorem bypass_pad {F W : Type*} {G : Bonds E V} {H : Bonds F W} (t : Inclusion G H)
    (d : V → ℕ) (r : W → ℕ) (m M : ℕ) (hr : ∀ v, r (t.vertices v) = d v)
    (a : V) (N : Counts E) (h : Bypass G d m M a N) :
    Bypass H r m M (t.vertices a) (pad t.edges N) := by
  obtain ⟨u,v,hu,hv,hp,hn⟩ := h
  refine ⟨t.vertices u,t.vertices v,by rwa [hr],by rwa [hr],?_,?_⟩
  · rw [← mem_cluster, t.cluster_pad]
    exact ⟨v,hp,rfl⟩
  · rw [← mem_cluster, t.cluster_pad]
    rintro ⟨u',hu',he⟩
    exact hn (t.vertices.injective he ▸ hu')

variable {β B C : ℝ} {m M : ℕ}

theorem GapScale.bypass_rate_zero (g : GapScale β B C m M)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (a x : S) :
    eventMass (spinGraph S) j (pair a x) 0 (Bypass (spinGraph S) (spinRadius S) m M a) ≤
      correlation (spinGraph S) j (pair a x) * gapError B C m M := by
  have hn := neutral_rate g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared m M
    g.small g.large g.gap S j j hj hub hj hub (fun _ _ => rfl) a x a a
  rw [pair_self,correlation_zero _ _ hj,mul_one] at hn
  apply le_trans _ hn
  apply pairW_mono _ _ _ _ _ hj hj (onTotal_one_bound _) (neutralCount_bound _ _ _ _ _ _ _)
  intro n k _ _
  unfold onTotal
  split
  next hc => exact bypass_count _ _ m M (spinRadius_height S) g.gap a x n k hc
  · exact neutralCount_nonneg _ _ _ _ _ _ _ _ _

/-- The mass of any such crossing in a supplemented current carries
the full source correlation as a factor, even for a missing connection
or a repeated pair. No correlation was used as a denominator. -/
theorem GapScale.bypass_rate (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ β) (a x : S) :
    eventMass (spinGraph S) j (pair a x) 0 (Bypass (spinGraph S) (radiusAt S o) m M a) ≤
      correlation (spinGraph S) j (pair a x) * gapError B C m M := by
  let T := S.map (shift (-o))
  let f := spinShiftInclusion S (-o)
  have hrad (v : S) : spinRadius T (f.vertices v) = radiusAt S o v := by
    unfold radiusAt
    rw [sub_eq_add_neg]
    rfl
  have hp := pad_range f.edges j β g.top_nonneg hj hub
  have hc := g.bypass_rate_zero T _ (fun e => (hp e).1) (fun e => (hp e).2)
    (f.vertices a) (f.vertices x)
  unfold eventMass at hc
  rw [← pad_pair, f.correlation_pad] at hc
  have hW := f.pairW_pad j j (pair a x) 0
  rw [pad_zero] at hW
  rw [hW] at hc
  apply le_trans _ hc
  let P := Bypass (spinGraph T) (spinRadius T) m M (f.vertices a)
  apply pairW_mono _ _ _ _ _ hj hj (onTotal_one_bound _)
    (fun n k => onTotal_one_bound P (pad f.edges n) (pad f.edges k))
  intro n k _ _
  unfold onTotal
  rw [← pad_add]
  split
  next h => rw [if_pos (bypass_pad f _ _ m M hrad a (n+k) h)]
  · split <;> simp

/-- A single arm either touches a forbidden side through the root
or has some crossing, possibly far from that root. -/
def ArmFault (G : Bonds E V) (d : V → ℕ) (m M : ℕ) (T : Set V) (a : V) (n : Counts E) :
    Prop :=
  Touch G n (· ∈ T) a ∨ ¬Separated G n (fun u => d u ≤ m) (fun v => M < d v)

/-- Add an arbitrary vacuum configuration. If its new connections
destroy disjointness, the root must now touch the forbidden side. -/
theorem armFault_cover (G : Bonds E V) (d : V → ℕ) (m M : ℕ) (T : Set V)
    (hT : (∀ u, d u ≤ m → u ∈ T) ∨ (∀ v, M < d v → v ∈ T))
    (a : V) (n k : Counts E) (h : ArmFault G d m M T a n) :
    Touch G (n+k) (· ∈ T) a ∨ Bypass G d m M a (n+k) := by
  rcases h with ⟨u,hu,hp⟩ | hc
  · exact Or.inl ⟨u,hu,hp.mono le_self_add⟩
  unfold Separated Touch at hc
  push_neg at hc
  obtain ⟨u,hu,v,hv,hp⟩ := hc
  by_cases hs : Joined G (n+k) a u
  · left
    rcases hT with hl | hr
    · exact ⟨u,hl u hu,hs⟩
    · exact ⟨v,hr v hv,hs.trans (hp.mono le_self_add)⟩
  · exact Or.inr ⟨u,v,hu,hv.le,hp.mono le_self_add,hs⟩

/-- Only one new supplement is needed to control the union of the two
faults in a single arm. -/
theorem armFault_bound [Fintype E] [DecidableEq V] (G : Bonds E V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (d : V → ℕ) (m M : ℕ) (T : Set V)
    (hT : (∀ u, d u ≤ m → u ∈ T) ∨ (∀ v, M < d v → v ∈ T)) (a x : V) :
    observe G J (pair a x) (fun n => if ArmFault G d m M T a n then 1 else 0) ≤
      supplementedHit G J T a x + eventMass G J (pair a x) 0 (Bypass G d m M a) := by
  let F := fun n => if ArmFault G d m M T a n then (1 : ℝ) else 0
  have hF (n) : |F n| ≤ 1 := by unfold F; split <;> simp
  have he := pairW_first_test G J J (pair a x) 0 F hF
  rw [correlation_zero G J hJ, mul_one] at he
  apply le_trans (le_of_eq he.symm)
  unfold supplementedHit eventMass
  rw [← pairW_add _ _ _ _ _ _ _ (onTotal_one_bound _) (onTotal_one_bound _)]
  refine pairW_mono _ _ _ _ _ hJ hJ (fun n _ => hF n) (R := 1+1) ?_ ?_
  · intro n k
    exact (abs_add_le _ _).trans (add_le_add (onTotal_one_bound _ n k) (onTotal_one_bound _ n k))
  intro n k _ _
  unfold F onTotal
  by_cases h : ArmFault G d m M T a n
  · rw [if_pos h]
    rcases armFault_cover G d m M T hT a n k h with hp | hp
    · rw [if_pos hp]
      split <;> simp
    · rw [if_pos hp]
      split <;> simp
  · rw [if_neg h]
    split_ifs <;> simp

theorem GapScale.armFault_rate (g : GapScale β B C m M)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ β) (T : Set S)
    (hT : hitRegion S o m ⊆ T ∨ exitRegion S o M ⊆ T) (a x : S) :
    observe (spinGraph S) j (pair a x) (fun n =>
      if ArmFault (spinGraph S) (radiusAt S o) m M T a n then 1 else 0) ≤
    supplementedHit (spinGraph S) j T a x +
      correlation (spinGraph S) j (pair a x) * gapError B C m M := by
  apply le_trans _ (add_le_add (le_refl _) (g.bypass_rate S o j hj hub a x))
  exact armFault_bound _ _ hj _ _ _ T
    (hT.imp (fun h _ hv => h hv) (fun h _ hv => h hv)) a x

end
end IsingLattice
