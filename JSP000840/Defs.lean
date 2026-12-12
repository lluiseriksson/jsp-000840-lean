import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open SimpleGraph Finset
open scoped Classical

namespace JSP000840

section BasicCounts

variable {V : Type*} [Fintype V]

/-- Number of edges in a finite simple graph. -/
noncomputable def edgeCount (G : SimpleGraph V) : ℕ :=
  G.edgeFinset.card

/-- Number of triangles (3-cliques) in a finite simple graph. -/
noncomputable def triangleCount (G : SimpleGraph V) : ℕ :=
  (G.cliqueFinset 3).card

/-- Common neighbors of two vertices as a `Finset`. -/
noncomputable def commonNbrs (G : SimpleGraph V) (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- Number of common neighbors of `u` and `v`. -/
noncomputable def codeg (G : SimpleGraph V) (u v : V) : ℕ :=
  (commonNbrs G u v).card

lemma mem_commonNbrs {G : SimpleGraph V} {u v w : V} :
    w ∈ commonNbrs G u v ↔ G.Adj u w ∧ G.Adj v w := by
  simp [commonNbrs, SimpleGraph.mem_neighborFinset]

lemma commonNbrs_symm (G : SimpleGraph V) (u v : V) :
    commonNbrs G u v = commonNbrs G v u := by
  ext w
  simp [mem_commonNbrs, and_comm]

lemma codeg_symm (G : SimpleGraph V) (u v : V) :
    codeg G u v = codeg G v u := by
  simp [codeg, commonNbrs_symm]

lemma edgeCount_deleteEdge (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    edgeCount (G.deleteEdges {e}) + 1 = edgeCount G := by
  have h1 : ({e} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
    simpa using he
  have h2 : (G.edgeFinset \ {e}).card + 1 = G.edgeFinset.card := by
    simpa using Finset.card_sdiff_add_card_eq_card h1
  unfold edgeCount
  refine (congrArg (· + 1) ?_).trans h2
  apply Finset.card_bij (fun x _ => x)
  · intro x hx
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff, Set.mem_singleton_iff] at hx
    simp [SimpleGraph.mem_edgeFinset, hx.1, hx.2]
  · intro _ _ _ _ h; exact h
  · intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_singleton, SimpleGraph.mem_edgeFinset] at hx
    exact ⟨x, by simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, hx.1, hx.2], rfl⟩

omit [Fintype V] in
/-- A 3-clique `{u, v, w}` has cardinality 3 when `u, v, w` are pairwise adjacent. -/
lemma is3Clique_triple {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    G.IsNClique 3 ({u, v, w} : Finset V) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact huv
    · exact huw
    · exact huv.symm
    · exact (hxy rfl).elim
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
    · exact (hxy rfl).elim
  · have h1 : u ≠ v := huv.ne
    have h2 : u ≠ w := huw.ne
    have h3 : v ≠ w := hvw.ne
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h3]
    · simp [h1, h2]

end BasicCounts

end JSP000840
