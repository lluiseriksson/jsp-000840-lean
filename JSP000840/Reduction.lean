import JSP000840.Structure

/-! Reductions by edge and vertex deletion. -/
open Finset SimpleGraph
open scoped Classical
namespace JSP000840
variable {V : Type} [Fintype V] (G : SimpleGraph V)

lemma triangle_eq [DecidableEq V] [DecidableRel G.Adj] :
    triangleCount G = (G.cliqueFinset 3).card := by
  exact congrArg₂ (fun d e => (@cliqueFinset V G _ d e 3).card)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

lemma edge_eq [Fintype G.edgeSet] : edgeCount G = G.edgeFinset.card :=
  congrArg (fun d => (@edgeFinset V G d).card) (Subsingleton.elim _ _)

lemma delete_triangle_bound {u v : V} (huv : G.Adj u v) :
    triangleCount (G.deleteEdges {s(u,v)}) + codeg G u v ≤ triangleCount G := by
  rw [triangle_eq (G.deleteEdges {s(u,v)})]
  let S := (G.deleteEdges {s(u,v)}).cliqueFinset 3
  have hs : S ⊆ G.cliqueFinset 3 := cliqueFinset_mono G (deleteEdges_le _)
  have hc : codeg G u v ≤ ((G.cliqueFinset 3) \ S).card := by
    refine card_le_card_of_injOn (fun w => ({u,v,w} : Finset V)) ?_ ?_
    · intro w hw
      obtain ⟨hu,hv⟩ := mem_commonNbrs.mp hw
      refine mem_sdiff.mpr ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple huv hu hv), ?_⟩
      intro h
      have hh := (mem_cliqueFinset_iff.mp h).1 (by simp) (by simp) huv.ne
      simp at hh
    · intro a ha b _ he
      obtain ⟨hu,hv⟩ := mem_commonNbrs.mp ha
      dsimp only at he
      have hm : a ∈ ({u,v,b} : Finset V) := by rw [← he]; simp
      simpa [hu.ne.symm, hv.ne.symm] using hm
  change S.card + _ ≤ (G.cliqueFinset 3).card
  rw [add_comm]
  exact (Nat.add_le_add_right hc _).trans_eq (card_sdiff_add_card_eq_card hs)

lemma induced_triangles (S : Set V) [Fintype S] : triangleCount (G.induce S) ≤ triangleCount G := by
  rw [triangle_eq (G.induce S)]
  refine card_le_card_of_injOn (Finset.map (.subtype S)) ?_ (Finset.map_injective _).injOn
  intro t ht
  exact mem_cliqueFinset_iff.mpr ((isNClique_induce_iff S t 3).mp (mem_cliqueFinset_iff.mp ht))

lemma trim (m : ℕ) (h : m ≤ edgeCount G) :
    ∃ H : SimpleGraph V, edgeCount H = m ∧ triangleCount H ≤ triangleCount G := by
  unfold edgeCount at h
  obtain ⟨S,hS,he⟩ := exists_subset_card_eq (s := G.edgeFinset)
    (show G.edgeFinset.card - m ≤ G.edgeFinset.card by omega)
  refine ⟨G.deleteEdges S, ?_, ?_⟩
  case refine_2 =>
    rw [triangle_eq (G.deleteEdges S)]
    exact card_le_card (cliqueFinset_mono G (deleteEdges_le _))
  rw [edge_eq (G.deleteEdges S)]
  rw [edgeFinset_deleteEdges, card_sdiff_of_subset hS, he]
  omega

lemma quarter (n : ℕ) : n^2/4 = n/2 * (n/2+n%2) := by
  have hn : n = 2*(n/2)+n%2 := by omega
  have he := congrArg (fun x : ℕ => x^2) hn
  have hp : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases hp with h | h <;> rw [h] at he ⊢ <;> apply Nat.div_eq_of_lt_le <;> nlinarith

private lemma direct (n t : ℕ) (hn : Fintype.card V = n)
    (ht : t < n/2 ∨ n/2 = 1) (hm : edgeCount G = n^2/4+t) :
    t*(n/2) ≤ triangleCount G := by
  rw [quarter] at hm
  have he : (↑(n%2) : ℤ) = 0 ∨ (↑(n%2) : ℤ) = 1 := by omega
  have hh := cut_theorem G (↑(n/2)) (↑(n%2)) t he (by omega) (by omega)
    (by omega) (by unfold edgeCount at hm; exact_mod_cast hm)
  unfold triangleCount
  exact_mod_cast hh

/-- The extra alternative at half-order one includes the small Rademacher cases.
Allowing surplus edges lets the odd-order reduction discard any low-degree vertex. -/
theorem supersaturation (n t : ℕ) (ht : t < n/2 ∨ n/2 = 1)
    {W : Type} [Fintype W] (hn : Fintype.card W = n) (F : SimpleGraph W)
    (hm : n^2/4+t ≤ edgeCount F) : t*(n/2) ≤ triangleCount F := by
  induction n using Nat.strong_induction_on generalizing t W with
  | h n ih =>
    induction t using Nat.strong_induction_on generalizing F with
    | h t jt =>
      obtain _ | t := t
      · simp
      obtain ⟨H,he,hf⟩ := trim F _ hm
      refine le_trans ?_ hf
      by_cases h : ∃ u v, H.Adj u v ∧ n/2 ≤ codeg H u v
      · obtain ⟨u,v,huv,hc⟩ := h
        have hd := edgeCount_deleteEdge H (e := s(u,v)) (by simpa using huv)
        have hk := jt t (by omega) (by omega) (H.deleteEdges {s(u,v)}) (by omega)
        rw [Nat.succ_mul]
        exact le_trans (Nat.add_le_add hk hc) (delete_triangle_bound H huv)
      by_cases hv : n%2 = 1 ∧ ∃ x, H.degree x ≤ n/2
      · obtain ⟨ho,x,hx⟩ := hv
        let S : Set W := {x}ᶜ
        have hs : Fintype.card S = n-1 := by
          unfold S
          rw [Fintype.card_compl_set, hn]; simp
        have ha : (n-1)/2 = n/2 := by omega
        have hb : n^2/4 = (n-1)^2/4 + n/2 := by
          rw [quarter, quarter, ha, ho, show (n-1)%2 = 0 by omega]
          ring
        have hm' : (n-1)^2/4+(t+1) ≤ edgeCount (H.induce S) := by
          unfold S
          have hh := (card_edgeFinset_induce_compl_singleton H x).trans (card_edgeFinset_deleteIncidenceSet H x)
          have heq : edgeCount (H.induce {x}ᶜ) = edgeCount H - H.degree x := by
            rw [edge_eq (H.induce {x}ᶜ)]
            exact hh
          rw [heq]
          omega
        have hk := ih (n-1) (by omega) (t+1) (by omega) hs (H.induce S) hm'
        rw [ha] at hk
        exact hk.trans (induced_triangles H S)
      exact direct H n (t+1) hn ht he

end JSP000840
