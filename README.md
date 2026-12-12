# JSP-000840 | Rademacher-Turan triangle counting

This Lean 4.34.1 project proves [Erdos problem 1010](https://www.erdosproblems.com/1010).
If a simple graph on `n` vertices has exactly `floor(n²/4) + t` edges and
`t < floor(n/2)`, it has at least `t * floor(n/2)` triangles.

The entry point is [JSP000840/RademacherTuran.lean](JSP000840/RademacherTuran.lean).
Import `JSP000840` to use `JSP000840.erdos_1010`.

```lean
theorem erdos_1010 : ∀ n t : ℕ, t < n / 2 → ∀ G : SimpleGraph (Fin n),
    G.edgeFinset.card = n ^ 2 / 4 + t → t * (n / 2) ≤ (G.cliqueFinset 3).card
```

Natural number division gives both floors. Mathlib counts each triangle once
as a three-element clique. The same file proves the Rademacher case for all
orders and the original linear range with constant `1/4`.

## Proof guide

[Reduction.lean](JSP000840/Reduction.lean) uses strong induction on the
order and the excess. Deleting an edge with at least `floor(n/2)` common
neighbors pays for one unit of excess. At odd order, deleting a vertex of
degree at most `floor(n/2)` preserves the required bound.

The remaining argument also works directly for the whole range. Write
`n = 2r + e`, with `e` zero or one. Choose a maximum cut with part sizes
`r + z + e` and `r - z`. If there are `m` missing cross edges, the number
of internal edges is `t + m + z(z + e)`.

1. [Counts.lean](JSP000840/Counts.lean) counts ordered triangles.
   [Cut.lean](JSP000840/Cut.lean) sums the cuts defined by all vertex
   neighborhoods. In a counterexample this forces `m + z(z + e) ≤ r - 3`.
2. Each internal edge would give a triangle with every opposite vertex
   if all cross edges were present. [Loss.lean](JSP000840/Loss.lean)
   bounds the shortfall by summing internal degrees at missing cross edges.
   For a pair whose degree sum reaches `r`, it separates the pairs at
   either endpoint from the pairs avoiding both.
3. [Arithmetic.lean](JSP000840/Arithmetic.lean) bounds that sum using the
   local optimality of the cut. [Structure.lean](JSP000840/Structure.lean)
   combines the estimates to give at least `tr` triangles.

## Reproduction

Install elan. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json)
pin Lean and Mathlib v4.34.1. From a fresh checkout run

```sh
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' JSP000840/*.lean | sort -u)
lake build
cat > /tmp/check840.lean <<'LEAN'
import JSP000840
#check @JSP000840.erdos_1010
#print axioms JSP000840.erdos_1010
LEAN
lake env lean /tmp/check840.lean
```

The expected axiom list is `[propext, Classical.choice, Quot.sound]`.

## Credit and sources

P. Erdos formulated the conjecture and proved a linear range in
*On a theorem of Rademacher-Turan* (1962), pp. 122-127.
L. Lovasz and M. Simonovits (1976), *On the number of complete subgraphs
of a graph*, pp. 431-441, and N. Khadzhiivanov and V. Nikiforov (1981),
[pp. 969-970](https://www.erdosproblems.com/bibs/NiKh81), independently
solved the mathematical problem. See also Lovasz and Simonovits,
[Theorem 4, p. 463](https://users.renyi.hu/~miki/LovSimBirk.pdf).

Lean 4 formalization by Lluis Eriksson ([@lluiseriksson](https://github.com/lluiseriksson)),
developed with AI assistance under human direction and review.

The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1010.lean)
also points to [an earlier formalization by plby](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1010.lean).
Its proof outline and lemma names were consulted. This repository develops
its own Lean proofs, including a common maximum-cut estimate for both parities.

[MIT license](LICENSE)
