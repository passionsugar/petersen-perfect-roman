import Persistence
import PeriodicBridge

/-! Equivalence between a cyclic sequence of states and the inductive walks
used for the min-plus recurrence. Both encodings assign the same edge sum. -/
namespace PeriodicBridge

private def LegalSegment {n : Nat} (p : Fin (n+1) → State) : Prop :=
  ∀ i : Fin n, Edge (p i.castSucc) (p i.succ)

private def segmentCost {n : Nat} (p : Fin (n+1) → State) : Nat :=
  sumFin n (fun i => edgeWeight (p i.castSucc) (p i.succ))

private theorem segment_to_walk {n : Nat} (p : Fin (n+1) → State) (h : LegalSegment p) :
    Persistence.Walk act wt n (p 0) (p (Fin.last n)) (segmentCost p) := by
  induction n with
  | zero => exact Persistence.Walk.nil _
  | succ n ih =>
    let tail : Fin (n+1) → State := fun i => p i.succ
    have ht : LegalSegment tail := fun i => h i.succ
    obtain ⟨a, ha⟩ := edge_is_act (h 0)
    change act (p 0) a = tail 0 at ha
    have walk := ih tail ht
    rw [← ha] at walk
    have step := Persistence.Walk.cons a walk
    have ew : wt (p 0) a = edgeWeight (p 0) (tail 0) := by unfold wt; rw [ha]
    rw [ew] at step
    exact step

private theorem walk_to_segment {n : Nat} {s t : State} {c : Nat}
    (walk : Persistence.Walk act wt n s t c) :
    ∃ p : Fin (n+1) → State, p 0 = s ∧ p (Fin.last n) = t ∧
      LegalSegment p ∧ segmentCost p = c := by
  induction walk with
  | nil s =>
    exact ⟨fun _ => s, rfl, rfl, fun i => Fin.elim0 i, rfl⟩
  | @cons n s t d a _ ih =>
    obtain ⟨tail, h0, hend, hlegal, hcost⟩ := ih
    let p : Fin (n+2) → State := Fin.cases s tail
    refine ⟨p, rfl, ?_, ?_, ?_⟩
    · exact hend
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change Edge s (tail 0)
        rw [h0]
        exact act_edge s a
      · exact hlegal j
    · change edgeWeight s (tail 0) + segmentCost tail = wt s a + d
      rw [h0, hcost]
      rfl

private def closeWord {n : Nat} (hn : 0 < n) (w : Fin n → State) (i : Fin (n+1)) : State :=
  if hi : i.val < n then w ⟨i.val, hi⟩ else w ⟨0, hn⟩

private theorem closeWord_first {n : Nat} (hn : 0 < n) (w : Fin n → State) (i : Fin n) :
    closeWord hn w i.castSucc = w i := by
  simp [closeWord, i.isLt]

private theorem closeWord_next {n : Nat} (hn : 0 < n) (w : Fin n → State) (i : Fin n) :
    closeWord hn w i.succ = w (forward hn i) := by
  by_cases h : i.val + 1 < n <;> simp [closeWord, forward, h]

private theorem read_next {n : Nat} (hn : 0 < n) (p : Fin (n+1) → State)
    (he : p (Fin.last n) = p 0) (i : Fin n) :
    p i.succ = p (forward hn i).castSucc := by
  by_cases h : i.val + 1 < n
  · change p i.succ = p _
    simp [forward, h]
    rfl
  · have last : i.succ = Fin.last n := Fin.ext (by
      have := i.isLt
      change i.val + 1 = n
      omega)
    simpa [forward, h, last] using he

theorem closed_walk_iff {n : Nat} (hn : 0 < n) (cost : Nat) :
    (∃ w : Fin n → State, Closed hn w ∧ walkCost hn w = cost) ↔
    ∃ s : State, Persistence.Walk act wt n s s cost := by
  constructor
  · rintro ⟨w, hw, hc⟩
    let p := closeWord hn w
    have hleg : LegalSegment p := by
      intro i
      simpa only [p, closeWord_first, closeWord_next] using hw i
    have endeq : p (Fin.last n) = p 0 := by simp [p, closeWord, hn]
    have costeq : segmentCost p = walkCost hn w := by
      simp only [segmentCost, walkCost, p, closeWord_first, closeWord_next]
    have result := segment_to_walk p hleg
    rw [endeq, costeq, hc] at result
    exact ⟨p 0, result⟩
  · rintro ⟨s, hw⟩
    obtain ⟨p, h0, he, hleg, hc⟩ := walk_to_segment hw
    let w : Fin n → State := fun i => p i.castSucc
    have step := read_next hn p (he.trans h0.symm)
    refine ⟨w, ?_, ?_⟩
    · intro i
      have localEdge := hleg i
      rw [step i] at localEdge
      exact localEdge
    · change sumFin n _ = cost
      unfold segmentCost at hc
      simpa only [step, w] using hc

theorem romanMinimum_iff_walk {n : Nat} (hn : 0 < n) (cost : Nat) :
    RomanMinimum hn cost ↔
      (∃ s : State, Persistence.Walk act wt n s s cost) ∧
      ∀ c, (∃ s : State, Persistence.Walk act wt n s s c) → cost ≤ c := by
  have equiv (c : Nat) :=
    (attainable_iff hn c).symm.trans (closed_walk_iff hn c)
  rw [romanMinimum_iff]
  constructor
  · rintro ⟨got, low⟩
    refine ⟨(equiv cost).mp got, ?_⟩
    intro c hc
    obtain ⟨x, y, rfl⟩ := (equiv c).mpr hc
    exact low x y
  · rintro ⟨got, low⟩
    exact ⟨(equiv cost).mpr got, fun x y => low _ ((equiv _).mp ⟨x,y,rfl⟩)⟩

#print axioms romanMinimum_iff_walk

end PeriodicBridge
