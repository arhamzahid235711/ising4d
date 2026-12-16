import Ising4D.formal.ChargeEdge

/-!
# The sum over the eight bonds at the origin

Each incident bond has its fixed positive lattice orientation. Both
assignments of the terminal tests are summed. No rotational invariance
of the depleted domain is needed.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter IsingCurrent CurrentSwitch IsingCurrent.Detector Cylinder Depleted
open scoped Classical Topology

variable {β u M N : ℝ} {S : Finset Site} {h k : Site → ℝ}

theorem incident_card : (incidentEdges 0).card = 8 := by
  let f : Fin 4 → Edge := fun i => ⟨(0,step i),i,by simp⟩
  let g : Fin 4 → Edge := fun i => ⟨(-step i,0),i,by simp⟩
  have hf : Function.Injective f := fun _ _ he =>
    step_injective (congrArg (fun e : Edge => e.val.2) he)
  have hg : Function.Injective g := fun _ _ he =>
    step_injective (neg_injective (congrArg (fun e : Edge => e.val.1) he))
  have hd : Disjoint (univ.image f) (univ.image g) := by
    simp only [disjoint_left,mem_image]
    rintro _ ⟨i,_,rfl⟩ ⟨j,_,he⟩
    exact step_ne_zero i (congrArg (fun e : Edge => e.val.2) he.symm)
  have he : incidentEdges 0 = univ.image f ∪ univ.image g := by
    ext e
    rw [mem_incidentEdges,mem_union]
    constructor
    · rcases e with ⟨⟨a,b⟩,⟨i,hi⟩⟩
      change (0 : Site) = a ∨ 0 = b → _
      change b = a + step i at hi
      rintro (ha|hb)
      · left
        exact mem_image.mpr ⟨i,mem_univ i,Subtype.ext (Prod.ext ha (by simpa [← ha] using hi.symm))⟩
      · right
        have ha : -step i = a := by
          rw [← hb] at hi
          exact (neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hi.symm))
        exact mem_image.mpr ⟨i,mem_univ i,Subtype.ext (Prod.ext ha hb)⟩
    · rintro (hu|hu)
      · obtain ⟨_,_,rfl⟩ := mem_image.mp hu
        exact Or.inl rfl
      · obtain ⟨_,_,rfl⟩ := mem_image.mp hu
        exact Or.inr rfl
  rw [he,card_union_of_disjoint hd,card_image_of_injective _ hf,card_image_of_injective _ hg]
  simp

def atOrigin (R : Site → Site → (Site → ℝ) → (Site → ℝ) → ℝ) (h k : Site → ℝ) : ℝ :=
  ∑ e ∈ incidentEdges 0, (R e.val.1 e.val.2 h k + R e.val.1 e.val.2 k h)

theorem incident_in (p : S) (hp : p.val = 0) (e : bonds S) :
    incident (spinGraph S) {p} e ↔ label S e ∈ incidentEdges 0 := by
  rw [mem_incidentEdges,← hp]
  simp only [incident,Set.mem_singleton_iff]
  exact or_congr ⟨fun he => congrArg Subtype.val he.symm,fun he => Subtype.ext he.symm⟩
    ⟨fun he => congrArg Subtype.val he.symm,fun he => Subtype.ext he.symm⟩

set_option maxRecDepth 4096 in
theorem atOrigin_eq (p : S) (hp : p.val = 0) (hs : incidentEdges 0 ⊆ window S)
    (R : Site → Site → (Site → ℝ) → (Site → ℝ) → ℝ) (h k : Site → ℝ) :
    atOrigin R h k =
      ∑ e : bonds S, Price.speed (spinGraph S) p e *
        (R e.val.1 e.val.2 h k + R e.val.1 e.val.2 k h) := by
  simp only [atOrigin,Price.speed,ite_mul,one_mul,zero_mul,← sum_filter]
  symm
  refine sum_bij (fun e _ => label S e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    exact (incident_in p hp e).mp (mem_filter.mp he).2
  · exact fun _ _ _ _ he => (label S).injective he
  · intro e he
    let y : bonds S := ⟨e.val,mem_window.mp (hs he)⟩
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,(incident_in p hp y).mpr he⟩,rfl⟩

theorem atOrigin_bound (R : Site → Site → (Site → ℝ) → (Site → ℝ) → ℝ)
    {C : ℝ} (h1 : ∀ a b, ‖R a b h k‖ ≤ C) (h2 : ∀ a b, ‖R a b k h‖ ≤ C) :
    ‖atOrigin R h k‖ ≤ 16*C := by
  unfold atOrigin
  refine (norm_sum_le _ _).trans ?_
  have hb (e : Edge) : ‖R e.val.1 e.val.2 h k + R e.val.1 e.val.2 k h‖ ≤ C+C :=
    (norm_add_le _ _).trans (add_le_add (h1 _ _) (h2 _ _))
  refine (sum_le_sum (s := incidentEdges 0) (fun e _ => hb e)).trans_eq ?_
  rw [sum_const,incident_card,nsmul_eq_mul]
  norm_num
  ring

theorem atOrigin_tendsto {ι : Type*} {l : Filter ι}
    (R : ι → Site → Site → (Site → ℝ) → (Site → ℝ) → ℝ)
    (L : Site → Site → (Site → ℝ) → (Site → ℝ) → ℝ)
    (h1 : ∀ a b, Tendsto (fun s => R s a b h k) l (𝓝 (L a b h k)))
    (h2 : ∀ a b, Tendsto (fun s => R s a b k h) l (𝓝 (L a b k h))) :
    Tendsto (fun s => atOrigin (R s) h k) l (𝓝 (atOrigin L h k)) :=
  tendsto_finset_sum (incidentEdges 0) fun e _ => (h1 e.val.1 e.val.2).add (h2 e.val.1 e.val.2)

def density (β : ℝ) (F : Set Site) (d : ℕ) (h k : Site → ℝ) (S : Finset Site) (u : ℝ) : ℝ :=
  atOrigin (fun a b f g => windowPrice β u F d a b f g S) h k

def freeDensity (β : ℝ) (F : Set Site) (d : ℕ) (h k : Site → ℝ) (u : ℝ) : ℝ :=
  atOrigin (freeWindowPrice β u F d) h k

theorem density_eq (β : ℝ) (F : Set Site) (d : ℕ) (h k : Site → ℝ)
    (p : S) (hp : p.val = 0) (hw : incidentEdges 0 ⊆ window S) :
    density β F d h k S = Price.localContact (spinGraph S) β p (pullback S F)
      (fun x => h x.val) (fun y => k y.val) (spinRadius S) d := by
  funext u
  rw [density,atOrigin_eq p hp hw]
  refine sum_congr rfl fun e _ => congrArg (Price.speed (spinGraph S) p e * ·) ?_
  exact congrArg₂ (· + ·)
    (windowPrice_eq β u F d p ((spinGraph S).left e) ((spinGraph S).right e) hp h k)
    (windowPrice_eq β u F d p ((spinGraph S).left e) ((spinGraph S).right e) hp k h)

theorem density_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (d : ℕ) (hh : ∀ x, |h x| ≤ M) (hk : ∀ x, |k x| ≤ N) (S : Finset Site) :
    ‖density β F d h k S u‖ ≤ 16*(M*N*(chi β)^2) := by
  refine atOrigin_bound (fun a b f g => windowPrice β u F d a b f g S)
    (fun a b => windowPrice_bound hβ hs hu F d a b hh hk S) (fun a b => ?_)
  rw [mul_comm M N]
  exact windowPrice_bound hβ hs hu F d a b hk hh S

theorem density_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (d : ℕ) (hh : ∀ x, |h x| ≤ M) (hk : ∀ x, |k x| ≤ N) :
    Tendsto (fun S => density β F d h k S u) atTop (𝓝 (freeDensity β F d h k u)) :=
  atOrigin_tendsto (fun S a b f g => windowPrice β u F d a b f g S)
    (freeWindowPrice β u F d) (fun a b => windowPrice_tendsto hβ hs hu F d a b hh hk)
    (fun a b => windowPrice_tendsto hβ hs hu F d a b hk hh)

set_option maxRecDepth 4096 in
theorem density_nonneg (hβ : 0 ≤ β) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (d : ℕ) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) (S : Finset Site) :
    0 ≤ density β F d h k S u :=
  sum_nonneg (s := incidentEdges 0) fun e _ => add_nonneg (windowPrice_nonneg hβ hu F d e.val.1 e.val.2 hh hk S)
    (windowPrice_nonneg hβ hu F d e.val.1 e.val.2 hk hh S)

end
end IsingLattice.Charges
