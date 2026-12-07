import Lean

/-! Finite-horizon optimal walks and additive periodicity for a graph
with four labelled outgoing transitions at every vertex. -/
namespace Persistence

abbrev Cost := Option Nat

/-- A missing cost is positive infinity. -/
def best : Cost → Cost → Cost
  | none, b => b
  | a, none => a
  | some a, some b => if a ≤ b then some a else some b

def shift (k : Nat) : Cost → Cost
  | none => none
  | some a => some (k + a)

def four (c : Fin 4 → Cost) : Cost :=
  best (c 0) (best (c 1) (best (c 2) (c 3)))

/-- `Wins c P` means c is the attained minimum of the costs satisfying P,
or that c is infinity and no cost satisfies P. -/
def Wins (c : Cost) (P : Nat → Prop) : Prop :=
  match c with
  | none => ∀ w, ¬ P w
  | some d => P d ∧ ∀ w, P w → d ≤ w

theorem wins_congr {c : Cost} {P Q : Nat → Prop}
    (h : ∀ w, P w ↔ Q w) (hc : Wins c P) : Wins c Q := by
  cases c with
  | none => exact fun w hw => hc w ((h w).mpr hw)
  | some d => exact ⟨(h d).mp hc.1, fun w hw => hc.2 w ((h w).mpr hw)⟩

theorem best_wins {a b : Cost} {P Q : Nat → Prop}
    (ha : Wins a P) (hb : Wins b Q) :
    Wins (best a b) (fun w => P w ∨ Q w) := by
  cases a with
  | none =>
    cases b with
    | none => exact fun w h => h.elim (ha w) (hb w)
    | some v => exact ⟨Or.inr hb.1, fun w h => h.elim (fun hp => False.elim (ha w hp)) (hb.2 w)⟩
  | some u =>
    cases b with
    | none => exact ⟨Or.inl ha.1, fun w h => h.elim (ha.2 w) (fun hq => False.elim (hb w hq))⟩
    | some v =>
      by_cases h : u ≤ v
      · simp only [best, if_pos h]
        exact ⟨Or.inl ha.1, fun w hw => hw.elim (ha.2 w) (fun q => Nat.le_trans h (hb.2 w q))⟩
      · simp only [best, if_neg h]
        have h' : v ≤ u := by omega
        exact ⟨Or.inr hb.1, fun w hw => hw.elim (fun p => Nat.le_trans h' (ha.2 w p)) (hb.2 w)⟩

theorem shift_wins {c : Cost} {P : Nat → Prop} (k : Nat) (hc : Wins c P) :
    Wins (shift k c) (fun w => ∃ d, P d ∧ k + d = w) := by
  cases c with
  | none =>
    intro w ⟨d, hd, _⟩
    exact hc d hd
  | some d =>
    refine ⟨⟨d, hc.1, rfl⟩, ?_⟩
    intro w ⟨v, hv, eq⟩
    exact eq ▸ Nat.add_le_add_left (hc.2 v hv) k

theorem four_wins {c : Fin 4 → Cost} {P : Fin 4 → Nat → Prop}
    (hc : ∀ i, Wins (c i) (P i)) : Wins (four c) (fun w => ∃ i, P i w) := by
  apply wins_congr _ (best_wins (hc 0) (best_wins (hc 1) (best_wins (hc 2) (hc 3))))
  intro w
  constructor
  · intro hw
    rcases hw with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · intro ⟨i, hi⟩
    have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      have h := i.isLt
      have v : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases v with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rcases cases' with rfl | rfl | rfl | rfl
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))

variable {V : Type} (next : V → Fin 4 → V) (weight : V → Fin 4 → Nat)

/-- A path of exactly n labelled edges from s to t with total cost c. -/
inductive Walk : Nat → V → V → Nat → Prop where
  | nil (s : V) : Walk 0 s s 0
  | cons {n : Nat} {s t : V} {d : Nat} (a : Fin 4)
      (p : Walk n (next s a) t d) : Walk (n+1) s t (weight s a + d)

def step (D : V → V → Cost) (s t : V) : Cost :=
  four (fun a => shift (weight s a) (D (next s a) t))

def dist [DecidableEq V] : Nat → V → V → Cost
  | 0, s, t => if s = t then some 0 else none
  | n+1, s, t => step next weight (dist n) s t

theorem walk_optimal [DecidableEq V] (n : Nat) (s t : V) :
    Wins (dist next weight n s t) (Walk next weight n s t) := by
  induction n generalizing s t with
  | zero =>
    by_cases h : s = t
    · subst t
      simp only [dist, if_pos rfl, Wins]
      exact ⟨Walk.nil s, fun w _ => Nat.zero_le w⟩
    · simp only [dist, if_neg h, Wins]
      intro w hw
      cases hw
      exact h rfl
  | succ n ih =>
    apply wins_congr _ (four_wins (fun a => shift_wins (weight s a) (ih (next s a) t)))
    intro w
    constructor
    · intro ⟨a, d, hd, eq⟩
      exact eq ▸ Walk.cons a hd
    · intro hw
      cases hw with
      | cons a hp => exact ⟨a, _, hp, rfl⟩

theorem shift_best (k : Nat) (a b : Cost) :
    best (shift k a) (shift k b) = shift k (best a b) := by
  cases a with
  | none => cases b <;> rfl
  | some u =>
    cases b with
    | none => rfl
    | some v =>
      by_cases h : u ≤ v
      · have h' : k+u ≤ k+v := by omega
        simp [best, shift, h, h']
      · have h' : ¬ k+u ≤ k+v := by omega
        simp [best, shift, h, h']

theorem shift_commute (k j : Nat) (c : Cost) :
    shift k (shift j c) = shift j (shift k c) := by
  cases c with
  | none => rfl
  | some x => simp [shift, Nat.add_left_comm]

theorem step_shift (D : V → V → Cost) (k : Nat) (s t : V) :
    step next weight (fun u v => shift k (D u v)) s t =
      shift k (step next weight D s t) := by
  simp only [step, four]
  simp only [shift_commute (weight s _) k, shift_best]

/-- A single full-matrix identity propagates by Bellman's recurrence. -/
theorem dist_period [DecidableEq V] (b p k : Nat)
    (cert : ∀ s t, dist next weight (b+p) s t = shift k (dist next weight b s t))
    (n : Nat) (hn : b ≤ n) (s t : V) :
    dist next weight (n+p) s t = shift k (dist next weight n s t) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j generalizing s t with
  | zero => simpa only [Nat.add_zero] using cert s t
  | succ j ih =>
    have eq : b + (j+1) + p = (b+j+p)+1 := by omega
    have eq' : b + (j+1) = (b+j)+1 := by omega
    rw [eq, eq', dist, dist]
    have mat : dist next weight (b+j+p) =
        (fun u v => shift k (dist next weight (b+j) u v)) :=
      funext (fun u => funext (fun v => ih u v (by omega)))
    rw [mat, step_shift]

/-- Minimum over the diagonal indexed by a finite vertex enumeration. -/
def diagonal (D : V → V → Cost) : List V → Cost
  | [] => none
  | s :: rest => best (D s s) (diagonal D rest)

theorem diagonal_shift (D : V → V → Cost) (k : Nat) (vertices : List V) :
    diagonal (fun u v => shift k (D u v)) vertices = shift k (diagonal D vertices) := by
  induction vertices with
  | nil => rfl
  | cons v vs ih => rw [diagonal, ih, diagonal, shift_best]

theorem closed_optimal [DecidableEq V] (n : Nat) (vertices : List V) :
    Wins (diagonal (dist next weight n) vertices)
      (fun w => ∃ s, s ∈ vertices ∧ Walk next weight n s s w) := by
  induction vertices with
  | nil =>
    intro w ⟨s, hs, _⟩
    cases hs
  | cons v vs ih =>
    apply wins_congr _ (best_wins (walk_optimal next weight n v v) ih)
    intro w
    constructor
    · intro h
      rcases h with hv | ⟨s, hs, hw⟩
      · exact ⟨v, List.Mem.head _, hv⟩
      · exact ⟨s, List.Mem.tail _ hs, hw⟩
    · intro ⟨s, hs, hw⟩
      cases hs with
      | head => exact Or.inl hw
      | tail _ hs => exact Or.inr ⟨s, hs, hw⟩

theorem diagonal_period [DecidableEq V] (vertices : List V) (b p k : Nat)
    (cert : ∀ s t, dist next weight (b+p) s t = shift k (dist next weight b s t))
    (n : Nat) (hn : b ≤ n) :
    diagonal (dist next weight (n+p)) vertices =
      shift k (diagonal (dist next weight n) vertices) := by
  have mat : dist next weight (n+p) = (fun u v => shift k (dist next weight n u v)) :=
    funext (fun s => funext (fun t => dist_period next weight b p k cert n hn s t))
  rw [mat, diagonal_shift]

/-- From the full matrix certificate and finite closed-walk minima, obtain
the all-n formula for the diagonal minimum with genuine infinity. -/
theorem closed_formula [DecidableEq V] (vertices : List V)
    (cert : ∀ s t, dist next weight 26 s t = shift 4 (dist next weight 22 s t))
    (base : ∀ n, 10 ≤ n → n < 26 →
      diagonal (dist next weight n) vertices = some (4*((n+3)/4)))
    (n : Nat) (hn : 10 ≤ n) :
    diagonal (dist next weight n) vertices = some (4*((n+3)/4)) := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases h : n < 26
    · exact base n hn h
    · have low : 22 ≤ n-4 := by omega
      have rec := diagonal_period next weight vertices 22 4 4 cert (n-4) low
      have eq : n-4+4=n := by omega
      rw [eq] at rec
      rw [rec, ih (n-4) (by omega) (by omega), shift]
      apply congrArg some
      omega

/-- Extend a four-step recurrence and a finite block to the ceiling formula. -/
theorem formula_extend (g : Nat → Nat)
    (base : ∀ n, 10 ≤ n → n < 26 → g n = 4*((n+3)/4))
    (period : ∀ n, 22 ≤ n → g (n+4) = g n+4)
    (n : Nat) (hn : 10 ≤ n) : g n = 4*((n+3)/4) := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases h : n < 26
    · exact base n hn h
    · have low : 22 ≤ n-4 := by omega
      have rec := period (n-4) low
      have eq : n-4+4=n := by omega
      rw [eq] at rec
      have prev := ih (n-4) (by omega) (by omega)
      omega

end Persistence
