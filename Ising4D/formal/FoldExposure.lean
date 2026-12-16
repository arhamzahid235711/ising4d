import Ising4D.formal.FoldTouch

/-!
# Exposing reflected components in a single current

Reachability in the doubled count vector is stable under changes
away from the reached sites, when the starting set is invariant
under reflection. This exposes both the wet region and the reflected
closure of a marked component. The outside-source identity then
applies with an empty auxiliary current in its first slot.
-/

namespace IsingCurrent.Folding

open CurrentSwitch Finset
open scoped Classical
noncomputable section

variable {E V : Type*} {G : Bonds E V} {R : Mirror V} (D : Folding G R)

theorem incident_mirror (K : Set V) (hm : ∀ u ∈ K, R.reflect u ∈ K)
    (e : E) (he : incident G K e) : incident G K (D.bond e) := by
  have h := he.imp (hm _) (hm _)
  unfold incident
  rcases D.ends e with ⟨a,b⟩|⟨a,b⟩
  · rwa [a,b] at h
  · rw [a,b] at h
    exact h.symm

theorem reach_mirror (B : Set V) (hm : ∀ u ∈ B, R.reflect u ∈ B)
    (N : Counts E) (v : V) (hv : v ∈ reachFrom G (D.doubled N) (fun _ => False) B) :
    R.reflect v ∈ reachFrom G (D.doubled N) (fun _ => False) B := by
  obtain ⟨u,hu,h⟩ := hv
  exact ⟨R.reflect u,hm _ hu,D.reflect_joined N h⟩

theorem reach_exposed (B : Set V) (hm : ∀ u ∈ B, R.reflect u ∈ B) :
    Exposed G (fun m n => reachFrom G (D.doubled (m+n)) (fun _ => False) B) := by
  intro m n n' he
  let K := reachFrom G (D.doubled (m+n)) (fun _ => False) B
  have hd (e) (h : incident G K e) :
      D.doubled (m+n) e = D.doubled (m+n') e := by
    have he' := D.incident_mirror K (D.reach_mirror B hm _) e h
    simp only [doubled,Function.comp_apply,Pi.add_apply,he e h,he _ he']
  have hr := reachFrom_exposed G (fun _ => False) (fun _ => 0)
    (fun _ _ => B) (fun _ _ _ _ => rfl) 0 (D.doubled (m+n)) (D.doubled (m+n'))
    (by simpa only [zero_add] using hd)
  simpa only [zero_add] using hr

theorem wet_eq (N : Counts E) :
    D.wet N = reachFrom G (D.doubled N) (fun _ => False) {z | R.height z = 0} := by
  ext u
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z,hz,h.symm⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨z,hz,h.symm⟩

theorem wet_exposed : Exposed G (fun m n => D.wet (m+n)) := by
  simp only [D.wet_eq]
  refine D.reach_exposed _ fun u hu => ?_
  change R.height u = 0 at hu
  rw [R.plane u hu]
  exact hu

theorem wet_closed (N : Counts E) : ClosedFor G N (fun _ => False) (· ∈ D.wet N) := by
  rw [wet_eq]
  exact (reachFrom_closed G _ _ _).mono (D.le_doubled N)

theorem closure_eq (N : Counts E) (a : V) :
    D.closure N a = reachFrom G (D.doubled N) (fun _ => False) {a,R.reflect a} := by
  ext u
  constructor
  · rintro (h|h)
    · exact ⟨a,by simp,h⟩
    · exact ⟨R.reflect a,by simp,by simpa only [R.twice_apply] using D.reflect_joined N h⟩
  · rintro ⟨z,hz,h⟩
    rcases hz with rfl|h'
    · exact Or.inl h
    · have e : z = R.reflect a := h'
      subst z
      exact Or.inr (by simpa only [R.twice_apply] using D.reflect_joined N h)

theorem closure_exposed (a : V) : Exposed G (fun m n => D.closure (m+n) a) := by
  simp only [D.closure_eq]
  refine D.reach_exposed _ fun u hu => ?_
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl <;> simp

theorem closure_closed (N : Counts E) (a : V) :
    ClosedFor G N (fun _ => False) (· ∈ D.closure N a) := by
  rw [closure_eq]
  exact (reachFrom_closed G _ _ _).mono (D.le_doubled N)

theorem closure_self (N : Counts E) (a : V) : a ∈ D.closure N a :=
  Or.inl (Joins.refl _ _ _ _)

theorem closure_wet (N : Counts E) (a u : V) (h : u ∈ D.closure N a) :
    D.touch N u ↔ D.touch N a := by
  rcases h with h|h
  · exact (D.touch_iff _ h).symm
  · exact (D.touch_reflect N u).symm.trans (D.touch_iff _ h).symm

theorem closure_mirror (N : Counts E) (a u : V) :
    R.reflect u ∈ D.closure N a ↔ u ∈ D.closure N a := by
  simp only [closure,Set.mem_setOf,R.twice_apply,or_comm]

variable [Fintype E] [DecidableEq V]

theorem massOn_external (G : Bonds E V) (J : E → ℝ) (A B : Bits V) (K : Set V)
    (S : Counts E → Set V)
    (hs : Exposed G (fun m n => S (m+n)))
    (hc : ∀ N, ClosedFor G N (fun _ => False) (· ∈ S N))
    (hcut : cut (· ∈ K) (A+B) = A) (hJ : ∀ e, 0 ≤ J e) :
    massOn G J (A+B) (fun n => S n = K) =
      massOn G J A (fun n => S n = K) * correlation G (eraseSites G K J) B := by
  simpa only [massOn,onTotal,zero_add] using outside_switch_exposed G J A B K S hs hc hcut 0 hJ

theorem external_pair (G : Bonds E V) (J : E → ℝ) (A : Bits V) (a x : V) (K : Set V)
    (S : Counts E → Set V)
    (hs : Exposed G (fun m n => S (m+n)))
    (hc : ∀ N, ClosedFor G N (fun _ => False) (· ∈ S N))
    (hA : cut (· ∈ K) A = A) (ha : a ∉ K) (hx : x ∉ K) (hJ : ∀ e, 0 ≤ J e) :
    massOn G J (A + pair a x) (fun n => S n = K) =
      massOn G J A (fun n => S n = K) * remaining G J K a x := by
  have he : cut (· ∈ K) (A + pair a x) = A := by
    refine Eq.trans ?_ hA
    funext v
    by_cases hv : v ∈ K
    · have h₁ : v ≠ a := fun h => ha (h ▸ hv)
      have h₂ : v ≠ x := fun h => hx (h ▸ hv)
      simp [cut,hv,pair,site,h₁,h₂]
    · simp [cut,hv]
  rw [remaining,if_neg (not_or.mpr ⟨ha,hx⟩)]
  exact massOn_external G J A _ K S hs hc he hJ

end
end IsingCurrent.Folding
