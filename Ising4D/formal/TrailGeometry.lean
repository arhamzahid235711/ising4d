import Ising4D.formal.TrailMass

/-!
# Pointwise alternatives for a failed local connection

A bad site lies either behind a return of the inspected trail or in a
crossing left after the first visit to the actual terminal. In the first
case every distinct site of the initial segment in a prescribed window
can be charged, unless a short path reaches the outer height.
-/

namespace IsingCurrent.Trail

noncomputable section

open Detector Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (n : Counts E) (a : V) (r : V → ℕ)

def visited (k : ℕ) : Set V := {x | ∃ j, j ≤ k ∧ head G n a j = x}

theorem mem_visited {i k : ℕ} (h : i ≤ k) : head G n a i ∈ visited G n a k :=
  ⟨i,h,rfl⟩

theorem start_visited (k : ℕ) : a ∈ visited G n a k := ⟨0,Nat.zero_le _,rfl⟩

/-- Edges used between steps i and k are still present at step i.
Every vertex of this segment belongs to the indicated territory. -/
theorem segment (i k : ℕ) (hi : i ≤ k) (T : Set V)
    (ht : ∀ j, i ≤ j → j ≤ k → head G n a j ∈ T) :
    Joins G (back (seen G n a i) n) (incident G Tᶜ) (head G n a i) (head G n a k) := by
  induction k, hi using Nat.le_induction with
  | base => exact Joins.refl _ _ _ _
  | succ k hk ih =>
    have hprev := ih (fun j hj hj' => ht j hj (by omega))
    rcases traversed G n a k with hstay|⟨e,he,hpos,hend⟩
    · rw [hstay]
      exact hprev
    have he' : e ∉ seen G n a i := fun he' => he (seen_mono G n a hk he')
    have hn : 0 < back (seen G n a i) n e := by simp [back,replaceOn,he',hpos]
    have hx := ht k hk (by omega)
    have hy := ht (k+1) (by omega) le_rfl
    have hed : ¬ incident G Tᶜ e := by
      rcases hend with ⟨hl,hr⟩|⟨hr,hl⟩ <;> simp [incident,hl,hr,hx,hy]
    have hp := Joins.edge G _ _ e hn hed
    apply hprev.trans
    rcases hend with ⟨hl,hr⟩|⟨hr,hl⟩
    · rw [← hl,← hr]
      exact hp
    · rw [← hr,← hl]
      exact hp.symm

theorem initial_path (k : ℕ) :
    Joins G n (incident G (visited G n a k)ᶜ) a (head G n a k) := by
  have hp := segment G n a 0 k (Nat.zero_le _) (visited G n a k)
    (fun _ _ hj => mem_visited G n a hj)
  rw [head_zero] at hp
  exact hp.mono (le_add_self.trans_eq (split_counts _ _))

omit [Fintype E] [DecidableEq V] in
private theorem above_outside (R : ℕ) (T : Set V) (ht : ∀ v ∈ T, r v ≤ R)
    (e : E) (he : above G r R e) : incident G Tᶜ e :=
  he.imp (fun h hv => (not_le_of_gt h) (ht _ hv))
    (fun h hv => (not_le_of_gt h) (ht _ hv))

theorem initial_local (k R : ℕ) (ht : ∀ j, j ≤ k → r (head G n a j) ≤ R) :
    Joins G n (above G r R) a (head G n a k) := by
  apply (initial_path G n a k).relax
  apply above_outside G r R
  rintro _ ⟨j,hj,rfl⟩
  exact ht _ hj

def Returns (m : ℕ) : Set V :=
  {u | After G a u (fun k => Touch G k (fun v => r v ≤ m) u) n}

theorem visits_before_return (i j m : ℕ) (hi : i ≤ j) (hj : r (head G n a j) ≤ m) :
    visited G n a i ⊆ Returns G n a r m := by
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨l,hl,hfirst⟩ := first_before G n a k
  refine ⟨seen G n a l,⟨l,hfirst,rfl⟩,head G n a j,hj,?_⟩
  have hp := segment G n a l j (by omega) (visited G n a j) (fun _ _ h => mem_visited G n a h)
  rw [hfirst.1] at hp
  exact hp.relax fun _ he => he.elim

/-- If a visited point of height at most m needs a detour outside R,
a short path reaches R or the mark set costs at least the window budget. -/
theorem return_cover (j m R : ℕ) (hj : r (head G n a j) ≤ m)
    (hfail : ¬ Joins G n (above G r R) a (head G n a j))
    (U : Finset V) (b : ℝ) :
    ReachesHeight G n U b a r R ∨ b ≤ windowCount U (Returns G n a r m) := by
  have h := mt (initial_local G n a r j R) hfail
  push_neg at h
  obtain ⟨k,hk,hk'⟩ := h
  rcases le_total (windowCount U (visited G n a k)) b with hshort|hlong
  · exact Or.inl ⟨head G n a k,hk'.le,visited G n a k,start_visited G n a k,
      mem_visited G n a le_rfl,hshort,initial_path G n a k⟩
  · exact Or.inr (hlong.trans (windowCount_mono U (visits_before_return G n a r k j m hk hj)))
/-- Away from the visited vertices every count is still present. -/
theorem untouched (k : ℕ) (e : E)
    (h : ¬ incident G (visited G n a k) e) :
    back (seen G n a k) n e = n e := by
  have he : e ∉ seen G n a k := by
    intro h'
    obtain ⟨j,hj,hj'⟩ := inspected G n a k e h'
    apply h
    exact ((G.mem_inc _ _).mp hj').imp (fun h => ⟨j,hj.le,h⟩) (fun h => ⟨j,hj.le,h⟩)
  simp [back,replaceOn,he]

/-- If all low visited vertices are locally attached, a missed site
must reach height m in the residual counts. Otherwise its residual
component would be closed under all the original positive bonds. -/
theorem residual_escape (hr : Height G r) (k m R : ℕ) (hm : m ≤ R)
    (hloc : ∀ v ∈ visited G n a k, r v ≤ m → Joins G n (above G r R) a v)
    (z : V) (hz : Joined G n a z) (hf : ¬ Joins G n (above G r R) a z) :
    ∃ v, m ≤ r v ∧ Joined G (back (seen G n a k) n) z v := by
  let N := back (seen G n a k) n
  let K := cluster G N z
  by_contra h
  have hlow (v : V) (hv : v ∈ K) : r v < m := lt_of_not_ge fun he => h ⟨v,he,hv⟩
  have hK (v : V) (hv : v ∈ K) : Joins G n (above G r R) z v := by
    have hj := joins_within_localCluster G N (fun _ => False) z v hv
    have hn : N ≤ n := le_add_self.trans_eq (split_counts _ _)
    apply (hj.mono hn).relax
    exact fun e he => Or.inr (above_outside G r R K
      (fun w hw => (hlow w hw).le.trans hm) e he)
  have hdis (v : V) (hv : v ∈ K) : v ∉ visited G n a k :=
    fun ht => hf ((hloc v ht (hlow v hv).le).trans (hK v hv).symm)
  have hclosed : ClosedFor G n (fun _ => False) (· ∈ K) := by
    intro e he _
    by_cases ht : incident G (visited G n a k) e
    · have hstep := hr e
      constructor
      · intro hl
        have hv := ht.resolve_left (hdis _ hl)
        have h₁ := hlow _ hl
        have hs := hloc _ hv (by omega)
        have hed := Joins.edge G n (above G r R) e he (by unfold above; omega)
        exact (hf ((hs.trans hed.symm).trans (hK _ hl).symm)).elim
      · intro hu
        have hv := ht.resolve_right (hdis _ hu)
        have h₁ := hlow _ hu
        have hs := hloc _ hv (by omega)
        have hed := Joins.edge G n (above G r R) e he (by unfold above; omega)
        exact (hf ((hs.trans hed).trans (hK _ hu).symm)).elim
    · have he' : 0 < N e := by rwa [show N e = n e from untouched G n a k e ht]
      exact localCluster_closed G N (fun _ => False) z e he' (by simp)
  have ha : a ∈ K := (hz _ hclosed).mpr (mem_cluster_self G N z)
  exact hdis _ ha (start_visited G n a k)

omit [Fintype E] [DecidableEq V] in
theorem reaches_arm (hr : Height G r) (C : Cut) (z v : V)
    (hz : r z ≤ C.m) (hv : C.l ≤ r v) (hp : Joined G n z v) :
    (Arms G r C n).Nonempty := by
  obtain ⟨y,hy,py⟩ := hit_upper G r hr n _ _ _ C.l (hz.trans C.ml.le) hv hp
  obtain ⟨x,hx,px⟩ := hit_lower G r hr n _ _ _ C.m (C.ml.le.trans_eq hy.symm) hz py.symm
  refine ⟨x,hx,y,hy,px.symm.relax ?_⟩
  exact fun e he => he.elim Or.inr (fun h => Or.inl (Or.inr h))

/-- A failed local connection anywhere in the small box. -/
def Miss (M R : ℕ) : Prop :=
  ∃ z, r z ≤ M ∧ Joined G n a z ∧ ¬ Joins G n (above G r R) a z

/-- The three-way cover works even with an interior or repeated
terminal. The continuation from a mark need only hit the low box. -/
theorem miss_cover (hr : Height G r) (C : Cut) (R : ℕ) (hm : C.l ≤ R)
    (U : Finset V) (b : ℝ) (y : V) (hn : G.boundary n = pair a y)
    (h : Miss G n a r C.m R) :
    ReachesHeight G n U b a r R ∨
      After G a y (fun m => (Arms G r C m).Nonempty) n ∨
      b ≤ windowCount U (Returns G n a r C.l) := by
  obtain ⟨z,hz,hjoin,hfail⟩ := h
  obtain ⟨D,hD⟩ := prefix_source G n a y hn
  obtain ⟨k,hk,rfl⟩ := hD
  by_cases ht : ∀ v ∈ visited G n a k, r v ≤ C.l → Joins G n (above G r R) a v
  · obtain ⟨v,hv,hp⟩ := residual_escape G n a r hr k C.l R hm ht z hjoin hfail
    exact Or.inr (Or.inl ⟨seen G n a k,⟨k,hk,rfl⟩,reaches_arm G _ r hr C z v hz hv hp⟩)
  · push_neg at ht
    obtain ⟨_,⟨j,_,rfl⟩,hj,hfail'⟩ := ht
    exact (return_cover G n a r j C.l R hj hfail' U b).imp_right Or.inr

end
end IsingCurrent.Trail
