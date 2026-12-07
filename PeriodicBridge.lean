import Lean

/-!
The finite-state presentation of two cyclic binary words. Each state records
two outer and six inner bits. All indices have type `Fin n`; in particular the
last transition returns to the first state.
-/
namespace PeriodicBridge

structure State where
  a : Bool
  b : Bool
  p : Bool
  q : Bool
  r : Bool
  s : Bool
  t : Bool
  u : Bool
  deriving DecidableEq, Repr, Inhabited

def next (v : State) (newX newY : Bool) : State :=
  ⟨v.b, newX, v.q, v.r, v.s, v.t, v.u, newY⟩

def Edge (v w : State) : Prop := next v w.b w.u = w

def bit : Bool → Nat
  | false => 0
  | true => 1

def h (chosen : Bool) (count : Nat) : Nat :=
  if chosen then 2 else if count = 1 then 0 else 1

def edgeWeight (v w : State) : Nat :=
  h v.b (bit v.a + bit w.b + bit v.s) +
  h v.s (bit v.p + bit w.u + bit v.b)

def act (v : State) (a : Fin 4) : State :=
  next v (decide (2 ≤ a.val)) (decide (a.val % 2 = 1))

def wt (v : State) (a : Fin 4) : Nat := edgeWeight v (act v a)

theorem act_edge (v : State) (a : Fin 4) : Edge v (act v a) := rfl

theorem edge_is_act {v w : State} (e : Edge v w) : ∃ a : Fin 4, act v a = w := by
  let a : Fin 4 := ⟨2 * bit w.b + bit w.u, by cases w.b <;> cases w.u <;> decide⟩
  refine ⟨a, ?_⟩
  have eq : act v a = next v w.b w.u := by
    dsimp [act, a]
    cases w.b <;> cases w.u <;> rfl
  exact eq.trans e

def forward {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, hn⟩

def backward {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨n - 1, by omega⟩ else ⟨i.val - 1, by omega⟩

@[simp] theorem forward_backward {n : Nat} (hn : 0 < n) (i : Fin n) :
    forward hn (backward hn i) = i := by
  apply Fin.ext
  rcases i with ⟨i, hi⟩
  by_cases h : i = 0
  · subst i
    simp [backward, forward, show ¬ n - 1 + 1 < n by omega]
  · simp [backward, forward, h, hi, show i - 1 + 1 < n by omega,
      show i - 1 + 1 = i by omega]

@[simp] theorem backward_forward {n : Nat} (hn : 0 < n) (i : Fin n) :
    backward hn (forward hn i) = i := by
  apply Fin.ext
  rcases i with ⟨i, hi⟩
  by_cases h : i + 1 < n
  · simp [backward, forward, h]
  · simp [backward, forward, h, show n - 1 = i by omega]

def window {n : Nat} (hn : 0 < n) (x y : Fin n → Bool) (i : Fin n) : State :=
  let B := backward hn
  let F := forward hn
  ⟨x (B i), x i, y (B (B (B i))), y (B (B i)), y (B i), y i,
    y (F i), y (F (F i))⟩

def Closed {n : Nat} (hn : 0 < n) (w : Fin n → State) : Prop :=
  ∀ i, Edge (w i) (w (forward hn i))

theorem window_closed {n : Nat} (hn : 0 < n) (x y : Fin n → Bool) :
    Closed hn (window hn x y) := by
  intro i
  simp [Edge, next, window]

private theorem overlaps {v w : State} (e : Edge v w) :
    w.a = v.b ∧ w.p = v.q ∧ w.q = v.r ∧ w.r = v.s ∧
    w.s = v.t ∧ w.t = v.u := by
  change next v w.b w.u = w at e
  exact ⟨(congrArg State.a e).symm, (congrArg State.p e).symm,
    (congrArg State.q e).symm, (congrArg State.r e).symm,
    (congrArg State.s e).symm, (congrArg State.t e).symm⟩

theorem reconstruct {n : Nat} (hn : 0 < n) (w : Fin n → State)
    (hw : Closed hn w) (i : Fin n) :
    window hn (fun j => (w j).b) (fun j => (w j).s) i = w i := by
  have back (j : Fin n) := overlaps (hw (backward hn j))
  simp only [forward_backward] at back
  have front (j : Fin n) := overlaps (hw j)
  have ea := (back i).1
  have er := (back i).2.2.2.1
  have eq := (back i).2.2.1.trans (back (backward hn i)).2.2.2.1
  have ep := (back i).2.1.trans
    ((back (backward hn i)).2.2.1.trans
      (back (backward hn (backward hn i))).2.2.2.1)
  have et := (front i).2.2.2.2.1
  have eu := ((front (forward hn i)).2.2.2.2.1).trans (front i).2.2.2.2.2
  dsimp only [window]
  rw [← ea, ← er, ← eq, ← ep, et, eu]

theorem closed_iff_window {n : Nat} (hn : 0 < n) (w : Fin n → State) :
    Closed hn w ↔ ∃ x y : Fin n → Bool, w = window hn x y := by
  constructor
  · intro hw
    exact ⟨_, _, funext (fun i => (reconstruct hn w hw i).symm)⟩
  · rintro ⟨x, y, rfl⟩
    exact window_closed hn x y

theorem window_injective {n : Nat} (hn : 0 < n) {x y x' y' : Fin n → Bool}
    (eq : window hn x y = window hn x' y') : x = x' ∧ y = y' := by
  exact ⟨funext (fun i => congrArg State.b (congrFun eq i)),
         funext (fun i => congrArg State.s (congrFun eq i))⟩

def outerCount {n : Nat} (hn : 0 < n) (x y : Fin n → Bool) (i : Fin n) : Nat :=
  bit (x (backward hn i)) + bit (x (forward hn i)) + bit (y i)

def innerCount {n : Nat} (hn : 0 < n) (x y : Fin n → Bool) (i : Fin n) : Nat :=
  let B := backward hn
  let F := forward hn
  bit (y (B (B (B i)))) + bit (y (F (F (F i)))) + bit (x i)

def columnCost {n : Nat} (hn : 0 < n) (x y : Fin n → Bool) (i : Fin n) : Nat :=
  h (x i) (outerCount hn x y i) + h (y i) (innerCount hn x y i)

theorem window_weight {n : Nat} (hn : 0 < n) (x y : Fin n → Bool) (i : Fin n) :
    edgeWeight (window hn x y i) (window hn x y (forward hn i)) =
      columnCost hn x y i := rfl

/- `sumFin` enumerates every index once, from zero to n-1. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sumFin n (fun i => f i.succ)

def walkCost {n : Nat} (hn : 0 < n) (w : Fin n → State) : Nat :=
  sumFin n (fun i => edgeWeight (w i) (w (forward hn i)))

def wordCost {n : Nat} (hn : 0 < n) (x y : Fin n → Bool) : Nat :=
  sumFin n (columnCost hn x y)

theorem attainable_iff {n : Nat} (hn : 0 < n) (value : Nat) :
    (∃ w : Fin n → State, Closed hn w ∧ walkCost hn w = value) ↔
    (∃ x y : Fin n → Bool, wordCost hn x y = value) := by
  constructor
  · rintro ⟨w, hw, hv⟩
    obtain ⟨x, y, rfl⟩ := (closed_iff_window hn w).mp hw
    exact ⟨x, y, hv⟩
  · rintro ⟨x, y, hv⟩
    exact ⟨window hn x y, window_closed hn x y, hv⟩

def marksTwo (label : Nat) : Bool := decide (label = 2)

def ValidAt (label count : Nat) : Prop := label ≤ 2 ∧ (label = 0 → count = 1)

theorem h_valid (b : Bool) (count : Nat) : ValidAt (h b count) count := by
  cases b <;> by_cases hc : count = 1 <;> simp [ValidAt, h, hc]

@[simp] theorem marks_h (b : Bool) (count : Nat) : marksTwo (h b count) = b := by
  cases b <;> by_cases hc : count = 1 <;> simp [marksTwo, h, hc]

theorem h_le {label count : Nat} (hv : ValidAt label count) :
    h (marksTwo label) count ≤ label := by
  obtain ⟨bound, zeroRule⟩ := hv
  by_cases two : label = 2
  · simp [h, marksTwo, two]
  · by_cases one : count = 1
    · simp [h, marksTwo, two, one]
    · simp [h, marksTwo, two, one]
      omega

/- Labels are natural numbers. `ValidAt` restricts them to 0, 1, 2 and
requires each zero to see exactly one 2 among its three neighbours. -/
def Roman {n : Nat} (hn : 0 < n) (a b : Fin n → Nat) : Prop :=
  let x := fun i => marksTwo (a i)
  let y := fun i => marksTwo (b i)
  ∀ i, ValidAt (a i) (outerCount hn x y i) ∧ ValidAt (b i) (innerCount hn x y i)

def labelCost {n : Nat} (a b : Fin n → Nat) : Nat := sumFin n (fun i => a i + b i)

theorem sumFin_mono {n : Nat} {f g : Fin n → Nat} (le : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (le 0) (ih (fun i => le i.succ))

theorem realize_word {n : Nat} (hn : 0 < n) (x y : Fin n → Bool) :
    ∃ a b : Fin n → Nat, Roman hn a b ∧ labelCost a b = wordCost hn x y := by
  let a := fun i => h (x i) (outerCount hn x y i)
  let b := fun i => h (y i) (innerCount hn x y i)
  have hx : (fun i => marksTwo (a i)) = x := funext (fun i => marks_h _ _)
  have hy : (fun i => marksTwo (b i)) = y := funext (fun i => marks_h _ _)
  refine ⟨a, b, ?_, rfl⟩
  dsimp only [Roman]
  rw [hx, hy]
  exact fun i => ⟨h_valid _ _, h_valid _ _⟩

theorem improve_label {n : Nat} (hn : 0 < n) (a b : Fin n → Nat) (hv : Roman hn a b) :
    ∃ x y : Fin n → Bool, wordCost hn x y ≤ labelCost a b := by
  refine ⟨fun i => marksTwo (a i), fun i => marksTwo (b i), sumFin_mono ?_⟩
  intro i
  exact Nat.add_le_add (h_le (hv i).1) (h_le (hv i).2)

def RomanMinimum {n : Nat} (hn : 0 < n) (cost : Nat) : Prop :=
  (∃ a b : Fin n → Nat, Roman hn a b ∧ labelCost a b = cost) ∧
  ∀ a b : Fin n → Nat, Roman hn a b → cost ≤ labelCost a b

theorem romanMinimum_iff {n : Nat} (hn : 0 < n) (cost : Nat) :
    RomanMinimum hn cost ↔
      (∃ x y : Fin n → Bool, wordCost hn x y = cost) ∧
      ∀ x y : Fin n → Bool, cost ≤ wordCost hn x y := by
  constructor
  · rintro ⟨⟨a, b, hv, he⟩, low⟩
    have all (x y : Fin n → Bool) : cost ≤ wordCost hn x y := by
      obtain ⟨u, v, hvalid, hcost⟩ := realize_word hn x y
      exact hcost ▸ low u v hvalid
    obtain ⟨x, y, better⟩ := improve_label hn a b hv
    exact ⟨⟨x, y, Nat.le_antisymm (he ▸ better) (all x y)⟩, all⟩
  · rintro ⟨⟨x, y, he⟩, low⟩
    obtain ⟨a, b, hv, hcost⟩ := realize_word hn x y
    refine ⟨⟨a, b, hv, hcost.trans he⟩, ?_⟩
    intro u v huv
    obtain ⟨X, Y, better⟩ := improve_label hn u v huv
    exact Nat.le_trans (low X Y) better

#print axioms attainable_iff
#print axioms romanMinimum_iff

end PeriodicBridge
