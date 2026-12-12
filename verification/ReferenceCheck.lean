import JSP000840
open SimpleGraph
open scoped Classical

example : ∀ n t : ℕ, t < n / 2 → ∀ G : SimpleGraph (Fin n),
    G.edgeFinset.card = n ^ 2 / 4 + t → t * (n / 2) ≤ (G.cliqueFinset 3).card :=
  JSP000840.erdos_1010
#print axioms JSP000840.erdos_1010

example : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.edgeFinset.card = n ^ 2 / 4 + 1 → n / 2 ≤ (G.cliqueFinset 3).card :=
  JSP000840.erdos_1010.variants.rademacher
#print axioms JSP000840.erdos_1010.variants.rademacher

example : ∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, t < c * n →
    ∀ G : SimpleGraph (Fin n), G.edgeFinset.card = n ^ 2 / 4 + t →
      t * (n / 2) ≤ (G.cliqueFinset 3).card :=
  JSP000840.erdos_1010.variants.erdos
#print axioms JSP000840.erdos_1010.variants.erdos
