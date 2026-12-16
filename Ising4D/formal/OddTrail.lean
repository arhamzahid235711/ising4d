import Ising4D.formal.PrefixSwitch
import Ising4D.formal.FirstExit

/-!
# An odd-edge trail with certified first visits

At each step inspect one previously unexamined bond incident to the
current head. The choice depends only on which bonds have been seen
and on the head. Stay put for an even count, move for an odd count.
The process may be continued beyond a target, but we only use the
part up to its first visit. The total count is removed on inspection.
-/

namespace IsingCurrent.Trail

noncomputable section

open Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V] (G : Bonds E V)

/-- Whether there is a fresh bond to inspect. -/
def pending (D : Finset E) (x : V) : Prop :=
  ∃ e, e ∈ G.inc x ∧ e ∉ D

def move (x : V) (e : E) (k : ℕ) : V :=
  if (k : Fin 2) = 0 then x else if G.left e = x then G.right e else G.left e

theorem move_cases (x : V) (e : E) (k : ℕ) (hx : e ∈ G.inc x) :
    move G x e k = x ∨ (0 < k ∧ Oriented G e x (move G x e k)) := by
  unfold move
  by_cases hk : (k : Fin 2) = 0
  · exact Or.inl (if_pos hk)
  apply Or.inr
  refine ⟨Nat.pos_of_ne_zero (fun h => hk (by simp [h])),?_⟩
  rw [if_neg hk]
  by_cases h : G.left e = x
  · exact Or.inl ⟨h,(if_pos h).symm⟩
  · have hx' := (G.mem_inc x e).mp hx
    exact Or.inr ⟨(hx'.resolve_left (Ne.symm h)).symm,(if_neg h).symm⟩

theorem move_boundary (x : V) (e : E) (k : ℕ) (hx : e ∈ G.inc x) :
    G.boundary (fun f => if f = e then k else 0) = pair x (move G x e k) := by
  rw [boundary_single,move]
  by_cases hk : (k : Fin 2) = 0
  · simp [hk]
  rw [if_neg hk,if_neg hk]
  by_cases h : G.left e = x
  · rw [if_pos h,h]
  · have hx' := (G.mem_inc x e).mp hx
    rw [if_neg h,hx'.resolve_left (Ne.symm h),pair_comm]

def step (n : Counts E) (s : Finset E × V) : Finset E × V :=
  if h : pending G s.1 s.2 then
    (insert h.choose s.1, move G s.2 h.choose (n h.choose))
  else s

def scan (n : Counts E) (a : V) : ℕ → Finset E × V
  | 0 => (∅,a)
  | k+1 => step G n (scan n a k)

def seen (n : Counts E) (a : V) (k : ℕ) : Finset E := (scan G n a k).1

def head (n : Counts E) (a : V) (k : ℕ) : V := (scan G n a k).2

variable (n : Counts E) (a : V)

@[simp] theorem seen_zero : seen G n a 0 = ∅ := rfl
@[simp] theorem head_zero : head G n a 0 = a := rfl

theorem scan_active (k : ℕ) (h : pending G (seen G n a k) (head G n a k)) :
    scan G n a (k+1) = (insert h.choose (seen G n a k),
      move G (head G n a k) h.choose (n h.choose)) :=
  dif_pos h

theorem scan_idle (k : ℕ) (h : ¬pending G (seen G n a k) (head G n a k)) :
    scan G n a (k+1) = scan G n a k := dif_neg h

theorem seen_active (k : ℕ) (h : pending G (seen G n a k) (head G n a k)) :
    seen G n a (k+1) = insert h.choose (seen G n a k) :=
  congrArg Prod.fst (scan_active G n a k h)

theorem seen_idle (k : ℕ) (h : ¬pending G (seen G n a k) (head G n a k)) :
    seen G n a (k+1) = seen G n a k :=
  congrArg Prod.fst (scan_idle G n a k h)

theorem head_active (k : ℕ) (h : pending G (seen G n a k) (head G n a k)) :
    head G n a (k+1) = move G (head G n a k) h.choose (n h.choose) :=
  congrArg Prod.snd (scan_active G n a k h)

theorem head_idle (k : ℕ) (h : ¬pending G (seen G n a k) (head G n a k)) :
    head G n a (k+1) = head G n a k :=
  congrArg Prod.snd (scan_idle G n a k h)

theorem seen_mono : Monotone (seen G n a) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases h : pending G (seen G n a k) (head G n a k)
  · rw [seen_active G n a k h]
    exact subset_insert _ _
  · rw [seen_idle G n a k h]

omit [Fintype E] in
private theorem front_step (D : Finset E) (e : E) (h : e ∉ D) :
    front (insert e D) n = front D n + (fun f => if f = e then n e else 0) := by
  funext f
  by_cases hf : f = e
  · subst f
    simp [front,replaceOn,h]
  · simp [front,replaceOn,hf]

/-- Already inspected bonds have the boundary from the starting
site to the present head. Even positive counts are included. -/
theorem scan_boundary (k : ℕ) :
    G.boundary (front (seen G n a k) n) = pair a (head G n a k) := by
  induction k with
  | zero =>
    have h : front ∅ n = 0 := by funext e; simp [front,replaceOn]
    rw [seen_zero,head_zero,h,Bonds.boundary_zero,pair_self]
  | succ k ih =>
    by_cases h : pending G (seen G n a k) (head G n a k)
    · rw [head_active G n a k h,seen_active G n a k h]
      rw [front_step n _ _ h.choose_spec.2,Bonds.boundary_add,ih,
        move_boundary G _ _ _ h.choose_spec.1,pair_chain]
    · rw [head_idle G n a k h,seen_idle G n a k h]
      exact ih

/-- No trajectory can get stuck before reaching its other source.
At least one of the incident residual counts then has odd parity. -/
theorem pending_of_ne (y : V) (hn : G.boundary n = pair a y) (k : ℕ)
    (h : head G n a k ≠ y) : pending G (seen G n a k) (head G n a k) := by
  have hb := residual_source G n y hn (scan_boundary G n a k)
  let u := head G n a k
  by_contra hp
  have hz : G.boundary (back (seen G n a k) n) u = 0 := by
    refine sum_eq_zero fun e he => ?_
    have hseen : e ∈ seen G n a k := by
      by_contra h'
      exact hp ⟨e,he,h'⟩
    simp [back,replaceOn,hseen]
  rw [hb] at hz
  simp [u,pair,site,h] at hz

theorem hits_source (y : V) (hn : G.boundary n = pair a y) :
    ∃ k, k ≤ Fintype.card E ∧ head G n a k = y := by
  by_contra! h
  have hk (k : ℕ) (h₀ : k ≤ Fintype.card E+1) : (seen G n a k).card = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp := pending_of_ne G n a y hn k (h k (by omega))
      rw [seen_active G n a k hp]
      rw [card_insert_of_not_mem hp.choose_spec.2,ih (by omega)]
  have h₁ := card_le_univ (seen G n a (Fintype.card E+1))
  rw [hk _ le_rfl] at h₁
  omega
theorem scan_agrees (m : Counts E) (k : ℕ)
    (h : ∀ e, e ∈ seen G n a k → n e = m e) : scan G n a k = scan G m a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp : scan G n a k = scan G m a k :=
      ih (fun e he => h e (seen_mono G n a (Nat.le_succ k) he))
    rw [scan,scan,← hp]
    by_cases hx : pending G (seen G n a k) (head G n a k)
    · have he := h hx.choose (by rw [seen_active G n a k hx]; exact mem_insert_self _ _)
      unfold step
      unfold seen head at hx
      rw [dif_pos hx,dif_pos hx,he]
    · unfold step
      unfold seen head at hx
      rw [dif_neg hx,dif_neg hx]

def First (u : V) (k : ℕ) : Prop :=
  head G n a k = u ∧ ∀ j, j < k → head G n a j ≠ u

theorem first_before (k : ℕ) : ∃ i, i ≤ k ∧ First G n a (head G n a k) i := by
  have h : ∃ j, head G n a j = head G n a k := ⟨k,rfl⟩
  exact ⟨Nat.find h,Nat.find_min' h rfl,Nat.find_spec h,fun _ hj => Nat.find_min h hj⟩

theorem first_unique {G : Bonds E V} {n : Counts E} {a u : V} {k j : ℕ}
    (h : First G n a u k) (h' : First G n a u j) : k = j := by
  rcases lt_trichotomy k j with hlt|he|hgt
  · exact (h'.2 k hlt h.1).elim
  · exact he
  · exact (h.2 j hgt h'.1).elim

/-- The inspection set up to the first visit to u. -/
def Prefix (u : V) (D : Finset E) : Prop :=
  ∃ k, First G n a u k ∧ seen G n a k = D

theorem prefix_unique {G : Bonds E V} {n : Counts E} {a u : V} {D T : Finset E}
    (h : Prefix G n a u D) (h' : Prefix G n a u T) : D = T := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨j,hj,rfl⟩ := h'
  exact congrArg (seen G n a) (first_unique hk hj)

theorem prefix_source (y : V) (hn : G.boundary n = pair a y) :
    ∃ D, Prefix G n a y D := by
  obtain ⟨k,_,hk⟩ := hits_source G n a y hn
  obtain ⟨i,_,hi⟩ := first_before G n a k
  rw [hk] at hi
  exact ⟨_,i,hi,rfl⟩

theorem prefix_transfer (m : Counts E) (u : V) (D : Finset E)
    (h : ∀ e, e ∈ D → n e = m e) (hp : Prefix G n a u D) : Prefix G m a u D := by
  obtain ⟨k,hk,rfl⟩ := hp
  have ht (i : ℕ) (hi : i ≤ k) := scan_agrees G n a m i
    (fun e he => h e (seen_mono G n a hi he))
  have hh (i : ℕ) (hi : i ≤ k) : head G n a i = head G m a i :=
    congrArg Prod.snd (ht i hi)
  exact ⟨k,⟨(hh _ le_rfl).symm.trans hk.1,
    fun j hj hj' => hk.2 j hj ((hh j hj.le).trans hj')⟩,
    congrArg Prod.fst (ht k le_rfl).symm⟩

/-- Thus the first visit is certified using the examined counts only.
There is no dependence on a future choice of terminal. -/
theorem prefix_certificate (u : V) (D : Finset E) :
    Certificate G D a u (fun n => Prefix G n a u D) := by
  constructor
  · exact fun n m h => ⟨prefix_transfer G n a m u D h,
      prefix_transfer G m a n u D fun e he => (h e he).symm⟩
  · rintro n ⟨k,hk,rfl⟩
    rw [scan_boundary,hk.1]

/-- Each new bond is incident to a previously visited vertex. -/
theorem inspected (k : ℕ) (e : E) (h : e ∈ seen G n a k) :
    ∃ j, j < k ∧ e ∈ G.inc (head G n a j) := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    have hold (h' : e ∈ seen G n a k) : ∃ j, j < k+1 ∧ e ∈ G.inc (head G n a j) := by
      obtain ⟨j,hj,he⟩ := ih h'
      exact ⟨j,by omega,he⟩
    by_cases hp : pending G (seen G n a k) (head G n a k)
    · rw [seen_active G n a k hp,mem_insert] at h
      rcases h with rfl|he
      · exact ⟨k,by omega,hp.choose_spec.1⟩
      · exact hold he
    · rw [seen_idle G n a k hp] at h
      exact hold h

theorem traversed (k : ℕ) :
    head G n a (k+1) = head G n a k ∨
      ∃ e, e ∉ seen G n a k ∧ 0 < n e ∧ Oriented G e (head G n a k) (head G n a (k+1)) := by
  by_cases hp : pending G (seen G n a k) (head G n a k)
  · rw [head_active G n a k hp]
    exact (move_cases G _ hp.choose _ hp.choose_spec.1).imp_right fun h =>
      ⟨hp.choose,hp.choose_spec.2,h⟩
  · exact Or.inl (head_idle G n a k hp)

end
end IsingCurrent.Trail
