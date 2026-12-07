import PeriodicBridge

/-! Vertex adjacency and uniqueness of a defending neighbour in P(n,3).
A neighbour is counted as a distinct graph vertex. -/
namespace PetersenGraph
open PeriodicBridge

inductive Vertex (n : Nat) where
  | outer (i : Fin n)
  | inner (i : Fin n)
  deriving DecidableEq

def neighbours {n : Nat} (hn : 0 < n) : Vertex n → Vertex n × Vertex n × Vertex n
  | .outer i => (.outer (backward hn i), .outer (forward hn i), .inner i)
  | .inner i => (.inner (backward hn (backward hn (backward hn i))),
      .inner (forward hn (forward hn (forward hn i))), .outer i)

def Adjacent {n : Nat} (hn : 0 < n) (v z : Vertex n) : Prop :=
  let t := neighbours hn v
  z = t.1 ∨ z = t.2.1 ∨ z = t.2.2

def PerfectRoman {n : Nat} (hn : 0 < n) (l : Vertex n → Nat) : Prop :=
  ∀ v, l v ≤ 2 ∧ (l v = 0 → ∃ z, (Adjacent hn v z ∧ l z = 2) ∧
    ∀ z', (Adjacent hn v z' ∧ l z' = 2) → z' = z)

private theorem forward_val {n : Nat} (hn : 0 < n) (i : Fin n) :
    (forward hn i).val = i.val + 1 ∨ ((forward hn i).val = 0 ∧ i.val + 1 = n) := by
  by_cases h : i.val + 1 < n
  · simp [forward, h]
  · have := i.isLt
    simp [forward, h, show i.val + 1 = n by omega]

private theorem back_front_ne {n : Nat} (hn : 7 ≤ n) (i : Fin n) :
    let h : 0 < n := by omega
    backward h i ≠ forward h i ∧
    backward h (backward h (backward h i)) ≠ forward h (forward h (forward h i)) := by
  let h : 0 < n := by omega
  let F := forward h
  have val (j : Fin n) : (F j).val = j.val + 1 ∨
      ((F j).val = 0 ∧ j.val + 1 = n) := forward_val h j
  constructor
  · intro he
    have cycle := congrArg (forward h) he
    simp only [forward_backward] at cycle
    have eq : i.val = (F (F i)).val := congrArg Fin.val cycle
    have h1 := val i
    have h2 := val (F i)
    omega
  · intro he
    have cycle := congrArg (fun j => forward h (forward h (forward h j))) he
    dsimp only at cycle
    simp only [forward_backward] at cycle
    have eq : i.val = (F (F (F (F (F (F i)))))).val := congrArg Fin.val cycle
    have h1 := val i
    have h2 := val (F i)
    have h3 := val (F (F i))
    have h4 := val (F (F (F i)))
    have h5 := val (F (F (F (F i))))
    have h6 := val (F (F (F (F (F i)))))
    omega

private theorem count_one {V : Type} (l : V → Nat) (a b c : V)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    bit (marksTwo (l a)) + bit (marksTwo (l b)) + bit (marksTwo (l c)) = 1 ↔
      ∃ z, ((z = a ∨ z = b ∨ z = c) ∧ l z = 2) ∧
        ∀ z', ((z' = a ∨ z' = b ∨ z' = c) ∧ l z' = 2) → z' = z := by
  let P (z : V) := l z = 2
  have count : bit (marksTwo (l a)) + bit (marksTwo (l b)) + bit (marksTwo (l c)) = 1 ↔
      (P a ∧ ¬P b ∧ ¬P c) ∨ (¬P a ∧ P b ∧ ¬P c) ∨ (¬P a ∧ ¬P b ∧ P c) := by
    by_cases ha : l a = 2 <;> by_cases hb : l b = 2 <;> by_cases hc : l c = 2 <;>
      simp [P, marksTwo, bit, ha, hb, hc]
  rw [count]
  constructor
  · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
    · refine ⟨a, ⟨Or.inl rfl, ha⟩, ?_⟩
      rintro z ⟨(rfl | rfl | rfl), hz⟩
      · rfl
      · exact (hb hz).elim
      · exact (hc hz).elim
    · refine ⟨b, ⟨Or.inr (Or.inl rfl), hb⟩, ?_⟩
      rintro z ⟨(rfl | rfl | rfl), hz⟩
      · exact (ha hz).elim
      · rfl
      · exact (hc hz).elim
    · refine ⟨c, ⟨Or.inr (Or.inr rfl), hc⟩, ?_⟩
      rintro z ⟨(rfl | rfl | rfl), hz⟩
      · exact (ha hz).elim
      · exact (hb hz).elim
      · rfl
  · rintro ⟨z, ⟨(rfl | rfl | rfl), hz⟩, unique⟩
    · exact Or.inl ⟨hz, fun hb => ab (unique b ⟨Or.inr (Or.inl rfl), hb⟩).symm,
        fun hc => ac (unique c ⟨Or.inr (Or.inr rfl), hc⟩).symm⟩
    · exact Or.inr (Or.inl ⟨fun ha => ab (unique a ⟨Or.inl rfl, ha⟩), hz,
        fun hc => bc (unique c ⟨Or.inr (Or.inr rfl), hc⟩).symm⟩)
    · exact Or.inr (Or.inr ⟨fun ha => ac (unique a ⟨Or.inl rfl, ha⟩),
        fun hb => bc (unique b ⟨Or.inr (Or.inl rfl), hb⟩), hz⟩)

theorem roman_iff {n : Nat} (hn : 7 ≤ n) (l : Vertex n → Nat) :
    Roman (by omega) (fun i => l (.outer i)) (fun i => l (.inner i)) ↔
      PerfectRoman (by omega) l := by
  let h : 0 < n := by omega
  have point (v : Vertex n) := count_one l (neighbours h v).1
    (neighbours h v).2.1 (neighbours h v).2.2
  have localEq (v : Vertex n) :
      let t := neighbours h v
      (bit (marksTwo (l t.1)) + bit (marksTwo (l t.2.1)) +
        bit (marksTwo (l t.2.2)) = 1) ↔
        ∃ z, (Adjacent h v z ∧ l z = 2) ∧ ∀ z', (Adjacent h v z' ∧ l z' = 2) → z' = z := by
    apply point v
    · cases v with
      | outer i => simpa [neighbours] using (back_front_ne hn i).1
      | inner i => simpa [neighbours] using (back_front_ne hn i).2
    · cases v <;> simp [neighbours]
    · cases v <;> simp [neighbours]
  constructor
  · intro hv v
    cases v with
    | outer i => exact ⟨(hv i).1.1, fun h0 => (localEq (.outer i)).mp ((hv i).1.2 h0)⟩
    | inner i => exact ⟨(hv i).2.1, fun h0 => (localEq (.inner i)).mp ((hv i).2.2 h0)⟩
  · intro hv i
    exact ⟨⟨(hv (.outer i)).1, fun h0 => (localEq (.outer i)).mpr ((hv (.outer i)).2 h0)⟩,
           ⟨(hv (.inner i)).1, fun h0 => (localEq (.inner i)).mpr ((hv (.inner i)).2 h0)⟩⟩

def weight {n : Nat} (l : Vertex n → Nat) : Nat :=
  labelCost (fun i => l (.outer i)) (fun i => l (.inner i))

theorem graph_minimum {n : Nat} (hn : 7 ≤ n) {cost : Nat}
    (m : RomanMinimum (n := n) (by omega) cost) :
    (∃ l : Vertex n → Nat, PerfectRoman (by omega) l ∧ weight l = cost) ∧
    ∀ l : Vertex n → Nat, PerfectRoman (by omega) l → cost ≤ weight l := by
  obtain ⟨⟨a,b,valid,c⟩, lower⟩ := m
  let witness : Vertex n → Nat
    | .outer i => a i
    | .inner i => b i
  exact ⟨⟨witness, (roman_iff hn witness).mp valid, c⟩,
    fun l hl => lower _ _ ((roman_iff hn l).mpr hl)⟩

#print axioms graph_minimum
end PetersenGraph
