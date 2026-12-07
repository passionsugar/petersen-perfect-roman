import Persistence
import PeriodicBridge

/-! Finite certificates for the generalized Petersen graph transfer matrix.
The Boolean binary tree caches the 256 entries of one matrix column. -/
namespace FiniteCertificate
open Persistence PeriodicBridge

abbrev Pair (α : Type) := α × α
abbrev Table (α : Type) := Pair (Pair (Pair (Pair (Pair (Pair (Pair (Pair (α))))))))

def tab (f : Bool → α) : Pair α := (f false, f true)
def pick (p : Pair α) (b : Bool) : α := if b then p.2 else p.1

@[simp] theorem pick_tab (f : Bool → α) (b : Bool) : pick (tab f) b = f b := by
  cases b <;> rfl

def make (f : State → α) : Table α :=
  tab (fun a => tab (fun b => tab (fun p => tab (fun q => tab (fun r => tab (fun s => tab (fun t => tab (fun u => f ⟨a, b, p, q, r, s, t, u⟩))))))))

def lookup (z : Table α) (v : State) : α :=
  pick (pick (pick (pick (pick (pick (pick (pick (z) v.a) v.b) v.p) v.q) v.r) v.s) v.t) v.u

@[simp] theorem lookup_make (f : State → α) (v : State) : lookup (make f) v = f v := by
  simp only [make, lookup, pick_tab]

def cache (t : State) : Nat → Table Cost
  | 0 => make (fun s => if s = t then some 0 else none)
  | n+1 =>
    let prev := cache t n
    make (fun s => four (fun a => shift (wt s a) (lookup prev (act s a))))

theorem cache_correct (n : Nat) (s t : State) :
    lookup (cache t n) s = dist act wt n s t := by
  induction n generalizing s with
  | zero => simp [cache, dist]
  | succ n ih => simp only [cache, lookup_make, dist, step, ih]

def both (f : Bool → List α) : List α := f false ++ f true

def states : List State :=
  both (fun a => both (fun b => both (fun p => both (fun q => both (fun r => both (fun s => both (fun t => both (fun u => [⟨a, b, p, q, r, s, t, u⟩]))))))))

theorem mem_both (f : Bool → List α) (b : Bool) {v : α} (h : v ∈ f b) : v ∈ both f := by
  cases b with
  | false => exact List.mem_append_of_mem_left _ h
  | true => exact List.mem_append_of_mem_right _ h

theorem mem_states (v : State) : v ∈ states := by
  rcases v with ⟨a, b, p, q, r, s, t, u⟩
  unfold states
  apply mem_both _ a
  apply mem_both _ b
  apply mem_both _ p
  apply mem_both _ q
  apply mem_both _ r
  apply mem_both _ s
  apply mem_both _ t
  apply mem_both _ u
  exact List.Mem.head _

def columnCheck (t : State) : Bool :=
  let before := cache t 22
  let after := cache t 26
  states.all (fun s => decide (lookup after s = shift 4 (lookup before s)))

def matrixCheck := states.all columnCheck

theorem matrix_checked : matrixCheck = true := by native_decide

theorem matrix_cert (s t : State) :
    dist act wt 26 s t = shift 4 (dist act wt 22 s t) := by
  have ht := List.all_eq_true.mp matrix_checked t (mem_states t)
  have hs := List.all_eq_true.mp (show states.all (fun v =>
      decide (lookup (cache t 26) v = shift 4 (lookup (cache t 22) v))) = true from ht) s (mem_states s)
  simpa only [cache_correct] using of_decide_eq_true hs

def expected (n : Nat) := if n = 9 then 10 else 4*((n+3)/4)

def diagonalCheck (n : Nat) : Bool :=
  decide (diagonal (fun s t => lookup (cache t n) s) states = some (expected n))

def below : Nat → List Nat
  | 0 => []
  | n+1 => n :: below n

theorem mem_below {n j : Nat} (h : j < n) : j ∈ below n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j = n
    · subst j
      exact List.Mem.head _
    · exact List.Mem.tail _ (ih (by omega))

def baseCheck := (below 26).all (fun n => decide (n < 7) || diagonalCheck n)

theorem base_checked : baseCheck = true := by native_decide

theorem base_cert (n : Nat) (lo : 7 ≤ n) (hi : n < 26) :
    diagonal (dist act wt n) states = some (expected n) := by
  have f := List.all_eq_true.mp base_checked n (mem_below hi)
  have h : ¬ n < 7 := by omega
  have eq : diagonalCheck n = true := by simpa [h] using f
  simpa only [cache_correct] using of_decide_eq_true eq

theorem exact_diagonal (n : Nat) (hn : 7 ≤ n) :
    diagonal (dist act wt n) states = some (expected n) := by
  by_cases hb : n < 26
  · exact base_cert n hn hb
  · have he : n ≠ 9 := by omega
    simp only [expected, if_neg he]
    apply closed_formula act wt states matrix_cert _ n (by omega)
    intro j lj uj
    have jne : j ≠ 9 := by omega
    simpa only [expected, if_neg jne] using base_cert j (by omega) uj

#print axioms exact_diagonal
end FiniteCertificate
