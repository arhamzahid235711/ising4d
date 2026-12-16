import Ising4D.formal.Neutral

/-!
# Path detection through two cuts

The height of an endpoint changes by at most one along each bond.
It need not be a graph distance. For each cut, test whether two
single-colour arms from height m to l are joined in the exterior of m.
The first application detects a connection missed within R. The
second detects when joining two such arms requires leaving a larger
radius. The hypotheses on single-colour detours and on components
missing both source components are explicit. All path statements
are pointwise in the two actual currents.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- Decreasing the set of forbidden bonds preserves a path. -/
theorem Joins.relax {G : Bonds E V} {N : Counts E} {I K : E → Prop} {x y : V}
    (p : Joins G N I x y) (h : ∀ e, K e → I e) : Joins G N K x y :=
  fun S hS => p S fun e he hi => hS e he (mt (h e) hi)

/-- A path can be chosen in the very local component that it reaches. -/
theorem joins_within_localCluster (G : Bonds E V) (N : Counts E) (I : E → Prop)
    (x y : V) (p : Joins G N I x y) :
    Joins G N (fun e => I e ∨ incident G (localCluster G N I x)ᶜ e) x y := by
  let K := localCluster G N I x
  intro S hS
  let T := fun z => z ∈ K ∧ S z
  have hc : ClosedFor G N I T := by
    intro e he hi
    have h := localCluster_closed G N I x e he hi
    by_cases hl : G.left e ∈ K
    · have hr : G.right e ∈ K := h.mp hl
      have hi' : ¬ incident G Kᶜ e := fun h' => h'.elim (fun h => h hl) (fun h => h hr)
      exact and_congr h (hS e he (not_or.mpr ⟨hi,hi'⟩))
    · have hr : G.right e ∉ K := mt h.mpr hl
      simp [T,hl,hr]
  have hx : x ∈ K := Joins.refl _ _ _ _
  have hy : y ∈ K := p
  simpa [T,hx,hy] using p T hc

namespace Detector

/-- The middle annulus runs from l to M with two cross sections u,v. -/
structure Cut where
  m : ℕ
  l : ℕ
  u : ℕ
  v : ℕ
  M : ℕ
  R : ℕ
  ml : m < l
  lu : l ≤ u
  uv : u ≤ v
  vM : v ≤ M
  MR : M ≤ R

variable (G : Bonds E V) (r : V → ℕ)

def Height : Prop := ∀ e, r (G.left e) ≤ r (G.right e) + 1 ∧
                           r (G.right e) ≤ r (G.left e) + 1

/-- Forbidden bonds for a path at heights at least d. -/
def below (d : ℕ) (e : E) : Prop := r (G.left e) < d ∨ r (G.right e) < d

/-- Forbidden bonds for a path at heights at most d. -/
def above (d : ℕ) (e : E) : Prop := d < r (G.left e) ∨ d < r (G.right e)

def belt (d D : ℕ) (e : E) : Prop := below G r d e ∨ above G r D e

def Arms (C : Cut) (n : Counts E) : Set V :=
  {x | r x = C.m ∧ ∃ y, r y = C.l ∧ Joins G n (belt G r C.m C.l) x y}

def Passage (N : Counts E) (I : E → Prop) (A B : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, Joins G N I x y

def Exterior (C : Cut) (n m : Counts E) : Prop :=
  Passage G (n+m) (below G r C.m) (Arms G r C n) (Arms G r C m)

def Capped (C : Cut) (R : ℕ) (n m : Counts E) : Prop :=
  Passage G (n+m) (belt G r C.m R) (Arms G r C n) (Arms G r C m)

/-- Every crossing component in the middle annulus touches one of
the two single-current source components. -/
def Clear (C : Cut) (a b : V) (n m : Counts E) : Prop :=
  ∀ x y, r x = C.u → r y = C.v → Joins G (n+m) (belt G r C.l C.M) x y →
    ∃ z, Joins G (n+m) (belt G r C.l C.M) x z ∧ (Joined G n a z ∨ Joined G m b z)

/-- Recover all relevant single-source connections inside R. -/
def Direct (C : Cut) (a : V) (n : Counts E) : Prop :=
  ∀ z, C.l ≤ r z → r z ≤ C.M → Joined G n a z → Joins G n (above G r C.R) a z

/-- A single-colour crossing away from the designated source. -/
def Stray (C : Cut) (a : V) (n : Counts E) : Prop :=
  ∃ x ∈ Arms G r C n, ¬ Joined G n a x

theorem capped_exterior (C : Cut) (R : ℕ) (n m : Counts E) :
    Capped G r C R n m → Exterior G r C n m := by
  rintro ⟨x,hx,y,hy,h⟩
  exact ⟨x,hx,y,hy,h.relax fun _ he => Or.inl he⟩

theorem false_positive (C : Cut) (a b : V) (n m : Counts E)
    (he : Exterior G r C n m) (hs : ¬ Joined G (n+m) a b) :
    Stray G r C a n ∨ Stray G r C b m := by
  obtain ⟨x,hx,y,hy,p⟩ := he
  by_cases ha : Joined G n a x
  · by_cases hb : Joined G m b y
    · have pc : Joined G (n+m) x y := p.relax (fun _ hf => hf.elim)
      exact (hs (((ha.mono le_self_add).trans pc).trans (hb.symm.mono le_add_self))).elim
    · exact Or.inr ⟨y,hy,hb⟩
  · exact Or.inl ⟨x,hx,ha⟩

private theorem hit (N : Counts E) (I F : E → Prop) (L W : V → Prop)
    (x y : V) (hx : L x) (hy : L y → W y)
    (hs : ∀ e, (L (G.left e) → ¬W (G.left e) → L (G.right e) ∧ ¬F e) ∧
               (L (G.right e) → ¬W (G.right e) → L (G.left e) ∧ ¬F e))
    (h : Joins G N I x y) :
    ∃ z, W z ∧ Joins G N (fun e => I e ∨ F e) x z := by
  by_contra hmiss
  let S := fun z => L z ∧ Joins G N (fun e => I e ∨ F e) x z
  have hn (z : V) (hz : S z) : ¬W z := fun hw => hmiss ⟨z,hw,hz.2⟩
  have hc : ClosedFor G N I S := by
    intro e he hi
    constructor
    · intro hl
      obtain ⟨hr,hf⟩ := (hs e).1 hl.1 (hn _ hl)
      exact ⟨hr,hl.2.trans (Joins.edge G N _ e he (not_or.mpr ⟨hi,hf⟩))⟩
    · intro hr
      obtain ⟨hl,hf⟩ := (hs e).2 hr.1 (hn _ hr)
      exact ⟨hl,hr.2.trans (Joins.edge G N _ e he (not_or.mpr ⟨hi,hf⟩)).symm⟩
  have hsy := (h S hc).mp ⟨hx,Joins.refl _ _ _ _⟩
  exact hn y hsy (hy hsy.1)

theorem hit_upper (hr : Height G r) (N : Counts E) (I : E → Prop)
    (x y : V) (d : ℕ) (hx : r x ≤ d) (hy : d ≤ r y) (h : Joins G N I x y) :
    ∃ z, r z = d ∧ Joins G N (fun e => I e ∨ above G r d e) x z := by
  apply hit G N I (above G r d) (fun z => r z ≤ d) (fun z => r z = d) x y hx (fun h => le_antisymm h hy) _ h
  intro e
  obtain ⟨hl,hs⟩ := hr e
  unfold above
  dsimp
  omega

theorem hit_lower (hr : Height G r) (N : Counts E) (I : E → Prop)
    (x y : V) (d : ℕ) (hx : d ≤ r x) (hy : r y ≤ d) (h : Joins G N I x y) :
    ∃ z, r z = d ∧ Joins G N (fun e => I e ∨ below G r d e) x z := by
  apply hit G N I (below G r d) (fun z => d ≤ r z) (fun z => r z = d) x y hx (fun h => le_antisymm hy h) _ h
  intro e
  obtain ⟨hl,hs⟩ := hr e
  unfold below
  dsimp
  omega

private theorem in_belt (N : Counts E) (d D : ℕ) (x y : V)
    (hx : d ≤ r x ∧ r x ≤ D) (p : Joins G N (belt G r d D) x y) :
    d ≤ r y ∧ r y ≤ D := by
  have hc : ClosedFor G N (belt G r d D) (fun z => d ≤ r z ∧ r z ≤ D) := by
    intro e _ h
    unfold belt below above at h
    omega
  exact (p _ hc).mp hx

/-- Obtain a middle contact along an exterior path to the remote wall. -/
theorem middle_contact (hr : Height G r) (C : Cut) (a b : V) (n m : Counts E)
    (hc : Clear G r C a b n m) (x y : V) (hx : r x ≤ C.m) (hy : C.R ≤ r y)
    (h : Joins G (n+m) (below G r C.m) x y) :
    ∃ z, C.l ≤ r z ∧ r z ≤ C.M ∧ Joins G (n+m) (belt G r C.m C.R) x z ∧
      (Joined G n a z ∨ Joined G m b z) := by
  have hmu := C.ml.le.trans C.lu
  have hvR := C.vM.trans C.MR
  obtain ⟨v,hv,p⟩ := hit_upper G r hr _ _ x y C.v
    (hx.trans (hmu.trans C.uv)) (hvR.trans hy) h
  obtain ⟨u,hu,q⟩ := hit_lower G r hr _ _ v x C.u (hv.symm ▸ C.uv) (hx.trans hmu) p.symm
  have qu : Joins G (n+m) (belt G r C.l C.M) u v := by
    apply q.symm.relax
    intro e he
    unfold belt above below at *
    have := C.lu
    have := C.vM
    omega
  obtain ⟨z,pz,hz⟩ := hc u v hu hv qu
  have hb := in_belt G r _ _ _ u z ⟨hu.symm ▸ C.lu, hu.symm ▸ C.uv.trans C.vM⟩ pz
  refine ⟨z,hb.1,hb.2,?_,hz⟩
  have loosen (e : E) (he : belt G r C.m C.R e) : belt G r C.m C.v e := by
    unfold belt above below at *
    omega
  have qv : Joins G (n+m) (belt G r C.m C.v) v u :=
    q.relax fun _ h => Or.inl h
  apply ((p.trans qv).relax loosen).trans
  apply pz.relax
  intro e he
  unfold belt above below at *
  have := C.ml
  have := C.MR
  omega


/-- A path which changes local reachability has two points on the inner
side joined through the exterior, with different local reachability.
This argument uses closed sets, so no choice of excursions is required. -/
private theorem interface_break (hr : Height G r) (N : Counts E) (d s R : ℕ)
    (hs : s ≤ R) (A B : Set V) (hA : ∀ x ∈ A, r x ≤ s) (hB : ∀ x ∈ B, r x ≤ s)
    (p : Passage G N (below G r d) A B) (hp : ¬ Passage G N (belt G r d R) A B) :
    ∃ x y, r x ≤ s ∧ x ∈ reachFrom G N (belt G r d R) A ∧
      r y ≤ s ∧ y ∉ reachFrom G N (belt G r d R) A ∧ Joins G N (below G r s) x y := by
  let S := reachFrom G N (belt G r d R) A
  let T := reachFrom G N (below G r s) (S ∩ {z | r z ≤ s})
  by_contra hf
  have heq (y : V) (hy : r y ≤ s) : y ∈ T ↔ y ∈ S := by
    constructor
    · rintro ⟨x,⟨h₁,h₂⟩,h⟩
      exact Classical.byContradiction fun hn => hf ⟨x,y,h₂,h₁,hy,hn,h⟩
    · exact fun h => ⟨y,⟨h,hy⟩,Joins.refl _ _ _ _⟩
  have hc : ClosedFor G N (below G r d) (· ∈ T) := by
    intro e he hi
    by_cases h : below G r s e
    · obtain ⟨h₁,h₂⟩ := hr e
      unfold below at h
      have hl : r (G.left e) ≤ s := by omega
      have hx : r (G.right e) ≤ s := by omega
      change G.left e ∈ T ↔ G.right e ∈ T
      rw [heq _ hl,heq _ hx]
      apply reachFrom_closed G N _ _ e he
      exact not_or.mpr ⟨hi, by unfold above; omega⟩
    · exact reachFrom_closed G N _ _ e he h
  obtain ⟨x,hx,y,hy,px⟩ := p
  have hx' : x ∈ T := (heq _ (hA x hx)).mpr ⟨x,hx,Joins.refl _ _ _ _⟩
  obtain ⟨z,hz,q⟩ := (heq _ (hB y hy)).mp ((px _ hc).mp hx')
  exact hp ⟨z,hz,y,hy,q⟩

private theorem reaches_wall (N : Counts E) (d s R : ℕ) (hd : d ≤ s) (x y : V)
    (h : Joins G N (below G r s) x y) (hn : ¬ Joins G N (belt G r d R) x y) :
    ∃ z, R ≤ r z ∧ Joins G N (below G r s) x z := by
  by_contra hf
  let S := Joins G N (below G r s) x
  let T := Joins G N (belt G r d R) x
  have hc : ClosedFor G N (below G r s) (fun z => S z ∧ T z) := by
    intro e he hi
    have p := Joins.edge G N (below G r s) e he hi
    have allowed (hl : S (G.left e)) (hr : S (G.right e)) :
        ¬ belt G r d R e := by
      have h1 : ¬ R ≤ r (G.left e) := fun h' => hf ⟨_,h',hl⟩
      have h2 : ¬ R ≤ r (G.right e) := fun h' => hf ⟨_,h',hr⟩
      unfold belt below above
      unfold below at hi
      omega
    constructor
    · rintro ⟨hl,h'l⟩
      have hr := Joins.trans hl p
      exact ⟨hr,Joins.trans h'l (Joins.edge _ _ _ e he (allowed hl hr))⟩
    · rintro ⟨hr,h'r⟩
      have hl := Joins.trans hr p.symm
      exact ⟨hl,Joins.trans h'r (Joins.edge _ _ _ e he (allowed hl hr)).symm⟩
  exact hn ((h _ hc).mp ⟨Joins.refl _ _ _ _,Joins.refl _ _ _ _⟩).2

/-- A point on a connected arm has a predecessor on the inner cross
section. The arm itself can be taken entirely inside the narrow belt. -/
theorem extract_arm (hr : Height G r) (C : Cut) (n : Counts E)
    (I : E → Prop) (x z : V) (hx : r x ≤ C.m) (hz : C.l ≤ r z)
    (p : Joins G n I x z) :
    ∃ v ∈ Arms G r C n, Joins G n (fun e => I e ∨ below G r C.m e) z v := by
  obtain ⟨v,hv,q⟩ := hit_lower G r hr n I z x C.m (C.ml.le.trans hz) hx p.symm
  obtain ⟨w,hw,pw⟩ := hit_upper G r hr n (below G r C.m) v z C.l (hv.symm ▸ C.ml.le) hz
    (q.symm.relax fun _ h => Or.inr h)
  exact ⟨v,⟨hv,w,hw,pw⟩,q⟩

private def Attached (C : Cut) (d : ℕ) (n : Counts E) (a : V) (A : Set V) : Prop :=
  ∀ z, C.l ≤ r z → r z ≤ C.M → Joined G n a z →
    ∃ u ∈ A, Joins G n (belt G r d C.R) u z

private theorem attach (hr : Height G r) (C : Cut) (d : ℕ) (hd : d ≤ C.m)
    (n N : Counts E) (hn : n ≤ N) (a : V) (A : Set V) (hA : ∀ x ∈ A, r x ≤ C.m)
    (ha : Attached G r C d n a A) (x z : V) (hl : C.l ≤ r z) (hu : r z ≤ C.M)
    (p : Joins G N (belt G r C.m C.R) x z) (hz : Joined G n a z) :
    x ∈ reachFrom G N (belt G r d C.R) A ∧
      ∃ w ∈ Arms G r C n, Joins G N (below G r C.m) x w := by
  obtain ⟨v,hv,q⟩ := ha z hl hu hz
  obtain ⟨w,hw,pw⟩ := extract_arm G r hr C n _ _ _ (hA _ hv) hl q
  constructor
  · refine ⟨v,hv,(q.mono hn).trans (p.symm.relax ?_)⟩
    intro e he
    unfold belt below above at he ⊢
    omega
  · exact ⟨w,hw,(p.relax fun _ h => Or.inl h).trans
      ((pw.mono hn).relax fun _ h => Or.inr h)⟩

private theorem detect_passage (hr : Height G r) (C : Cut) (d : ℕ) (hd : d ≤ C.m)
    (n m : Counts E) (a b : V) (A B : Set V)
    (hA : ∀ x ∈ A, r x ≤ C.m) (hB : ∀ x ∈ B, r x ≤ C.m)
    (ha : Attached G r C d n a A) (hb : Attached G r C d m b B)
    (hc : Clear G r C a b n m) (p : Passage G (n+m) (below G r d) A B)
    (hp : ¬ Passage G (n+m) (belt G r d C.R) A B) : Exterior G r C n m := by
  have hR := C.ml.le.trans (C.lu.trans (C.uv.trans (C.vM.trans C.MR)))
  obtain ⟨x,y,hx,hs,hy,ht,px⟩ :=
    interface_break G r hr _ d C.m C.R hR A B hA hB p hp
  have hxy : ¬ Joins G (n+m) (belt G r d C.R) x y :=
    fun q => ht ((q _ (reachFrom_closed _ _ _ _)).mp hs)
  obtain ⟨u,hu,pu⟩ := reaches_wall G r _ _ _ _ hd x y px hxy
  obtain ⟨v,hv,pv⟩ := reaches_wall G r _ _ _ _ hd y x px.symm fun p' => hxy p'.symm
  obtain ⟨s,hs₁,hs₂,ps,hs₃⟩ := middle_contact G r hr C a b n m hc x u hx hu pu
  obtain ⟨t,ht₁,ht₂,pt,ht₃⟩ := middle_contact G r hr C a b n m hc y v hy hv pv
  have has : Joined G n a s := by
    rcases hs₃ with h|h
    · exact h
    obtain ⟨⟨z,hz,pz⟩,_⟩ := attach G r hr C d hd m (n+m) le_add_self b B hB hb x s
      hs₁ hs₂ ps h
    obtain ⟨w,hw,pw⟩ := hs
    exact (hp ⟨w,hw,z,hz,pw.trans pz.symm⟩).elim
  have hbt : Joined G m b t := ht₃.resolve_left fun h =>
    ht (attach G r hr C d hd n (n+m) le_self_add a A hA ha y t ht₁ ht₂ pt h).1
  obtain ⟨z,hz,pz⟩ := (attach G r hr C d hd n (n+m) le_self_add a A hA ha x s
    hs₁ hs₂ ps has).2
  obtain ⟨w,hw,pw⟩ := (attach G r hr C d hd m (n+m) le_add_self b B hB hb y t
    ht₁ ht₂ pt hbt).2
  exact ⟨z,hz,w,hw,(pz.symm.trans px).trans pw⟩


/-- A true connection missed within R gives the exterior detector. -/
theorem first_cut (hr : Height G r) (C : Cut) (a b : V) (n m : Counts E)
    (hA : r a ≤ C.m) (hB : r b ≤ C.m)
    (ha : Direct G r C a n) (hb : Direct G r C b m)
    (hc : Clear G r C a b n m)
    (p : Joined G (n+m) a b) (hp : ¬ Joins G (n+m) (above G r C.R) a b) :
    Exterior G r C n m := by
  have side (v : V) (k : Counts E) (h : Direct G r C v k) :
      Attached G r C 0 k v {v} := by
    intro z hz h'z hs
    refine ⟨v,rfl,(h z hz h'z hs).relax ?_⟩
    intro e he
    rcases he with he|he
    · unfold below at he
      omega
    · exact he
  refine detect_passage G r hr C 0 (Nat.zero_le _) n m a b {a} {b} ?_ ?_
    (side _ _ ha) (side _ _ hb) hc ?_ ?_
  · simpa
  · simpa
  · exact ⟨a,rfl,b,rfl,p.relax fun e he => by unfold below at he; omega⟩
  · rintro ⟨x,hx,y,hy,q⟩
    rw [Set.mem_singleton_iff] at hx hy
    subst x
    subst y
    exact hp (q.relax fun _ he => Or.inr he)

/-- If the first detector cannot be witnessed locally through the
second wall, then the second exterior detector occurs. -/
theorem second_cut (hr : Height G r) (C D : Cut) (a b : V) (n m : Counts E)
    (hCD : C.l ≤ D.m) (hA : r a ≤ C.m) (hB : r b ≤ C.m)
    (ha : Direct G r D a n) (hb : Direct G r D b m)
    (hc : Clear G r D a b n m)
    (p : Exterior G r C n m) (hp : ¬ Capped G r C D.R n m) :
    Exterior G r D n m := by
  have hd := C.ml.le.trans hCD
  have side (v : V) (k : Counts E) (hv : r v ≤ C.m) (h : Direct G r D v k) :
      Attached G r D C.m k v (Arms G r C k) := by
    intro z hz h'z hs
    obtain ⟨w,hw,q⟩ := extract_arm G r hr C k _ _ _ hv
      (hCD.trans (D.ml.le.trans hz)) (h z hz h'z hs)
    exact ⟨w,hw,q.symm.relax fun _ he => Or.symm he⟩
  have small (k : Counts E) (x : V) (hx : x ∈ Arms G r C k) : r x ≤ D.m :=
    hx.1.le.trans hd
  exact detect_passage G r hr D C.m hd n m a b _ _ (small n) (small m)
    (side _ _ hA ha) (side _ _ hB hb) hc p hp

/-- The exceptional event in the middle annulus is bounded by the
actual neutral component count. The prescribed terminals may coincide
with their own roots. -/
theorem not_clear_count [Fintype V] (C : Cut) (a x b y : V) (n m : Counts E)
    (hc : ¬ Clear G r C a b n m) :
    1 ≤ neutralCount G (belt G r C.l C.M)
      (MeetsBoth (univ.filter fun z => r z = C.u) (univ.filter fun z => r z = C.v))
      a x b y n m := by
  let I := belt G r C.l C.M
  let P := univ.filter fun z => r z = C.u
  let Q := univ.filter fun z => r z = C.v
  let F := fun S : Set V =>
    if MeetsBoth P Q S then neutralIndicator G I a x b y S n m else 0
  have hn (S : Set V) (_ : S ∈ univ) : 0 ≤ F S := by
    unfold F neutralIndicator onTotal
    split_ifs <;> simp
  unfold Clear at hc
  push_neg at hc
  obtain ⟨u,v,hu,hv,p,h⟩ := hc
  let S := localCluster G (n+m) I u
  have hs : MeetsBoth P Q S :=
    ⟨⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,Joins.refl _ _ _ _⟩,
     ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,p⟩⟩
  have ha : OffSource G a x S n := Or.inr fun ⟨z,hz,hz'⟩ => (h z hz).1 hz'
  have hb : OffSource G b y S m := Or.inr fun ⟨z,hz,hz'⟩ => (h z hz).2 hz'
  apply le_trans _ (single_le_sum hn (mem_univ S))
  have ht : LocalComponent G I (n+m) S := ⟨u,rfl⟩
  simp [F,hs,neutralIndicator,ha,hb,onTotal,ht]

end Detector

end
end IsingCurrent
