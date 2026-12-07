import WalkBridge
import FiniteCertificate
import GraphModel

/-! Perfect Roman domination on the generalized Petersen graph P(n,3).
For n ≥ 7 the three listed neighbours of every vertex are distinct.
See `PeriodicBridge.Roman` for the explicit vertex-labelling predicate. -/
namespace Petersen

open PeriodicBridge Persistence FiniteCertificate

/-- A perfect Roman labelling of the stated weight exists, and every perfect
Roman labelling has at least that weight. -/
theorem perfectRoman_Petersen_three (n : Nat) (hn : 7 ≤ n) :
    RomanMinimum (n := n) (by omega)
      (if n = 9 then 10 else 4 * ((n+3)/4)) := by
  apply (romanMinimum_iff_walk (by omega) _).mpr
  have minimum := closed_optimal act wt n states
  rw [exact_diagonal n hn] at minimum
  have selected := minimum.1
  obtain ⟨start, _, walk⟩ := selected
  refine ⟨⟨start, walk⟩, ?_⟩
  intro w hw
  obtain ⟨s, path⟩ := hw
  exact minimum.2 w ⟨s, mem_states s, path⟩

#print axioms perfectRoman_Petersen_three

/-- The literal graph statement: there is a labelling meeting the formula,
and every admissible labelling of graph vertices has at least this weight.
Admissibility uses existence and uniqueness of a distinct defending vertex
in the adjacency relation of P(n,3). -/
theorem perfectRoman_graph (n : Nat) (hn : 7 ≤ n) :
    let cost := if n = 9 then 10 else 4 * ((n+3)/4)
    (∃ l : PetersenGraph.Vertex n → Nat,
      PetersenGraph.PerfectRoman (by omega) l ∧ PetersenGraph.weight l = cost) ∧
    ∀ l : PetersenGraph.Vertex n → Nat, PetersenGraph.PerfectRoman (by omega) l →
      cost ≤ PetersenGraph.weight l :=
  PetersenGraph.graph_minimum hn (perfectRoman_Petersen_three n hn)

#print axioms perfectRoman_graph

end Petersen
