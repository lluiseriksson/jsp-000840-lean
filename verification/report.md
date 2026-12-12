# Verification passed

The proof at [f9f17c4da97e21cef6c9c1b39ac25a9cc0c4ff80](https://github.com/lluiseriksson/jsp-000840-lean/tree/f9f17c4da97e21cef6c9c1b39ac25a9cc0c4ff80)
fully solves the stated triangle problem. The evidence below is a pre-submission self-check on 2026-12-12 UTC.

| Question | Judgment | Evidence |
| --- | --- | --- |
| Does the proof address JSP-000840, Erdos problem 1010? | Yes | The exported declaration has the reference type, including both floors and the strict range. |
| Did the specified commit pass? | Yes | Clean build, target checks, reference type checks and kernel replay succeeded. |
| Does it fully solve the problem? | Yes | The proof covers all orders, excesses in range and simple graphs. It has only the three standard axioms. |
| Does it meet the Lean completeness requirements for this verification? | Meets | The complete declaration is reproducible and has no additional hypotheses or unproved steps. |

This judgment concerns the mathematical statement and the Lean evidence. It does not decide attribution, acceptance or eligibility. No awards PR was under review.

## Sources and coverage

The [catalog entry](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0801-0900.md#JSP-000840)
identifies the problem by its publications. [Erdos, 1962, p. 122](https://users.renyi.hu/~p_erdos/1962-09.pdf#page=1)
states the conjecture. The specific question is [problem 1010](https://www.erdosproblems.com/1010).
The formal reference is [Formal Conjectures, revision 9c07ad1](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/ErdosProblems/1010.lean).
The supplied file and downloaded reference both have SHA-256
`9a03a64ebfcd9402480a442566941fd2a6887c5d73adbeed4e4ebc32d5f6421f`.

The [proof entry](https://github.com/lluiseriksson/jsp-000840-lean/blob/f9f17c4da97e21cef6c9c1b39ac25a9cc0c4ff80/JSP000840/RademacherTuran.lean#L10-L14)
is `JSP000840.erdos_1010`. The two statement lines match the reference verbatim.

```lean
theorem erdos_1010 : ∀ n t : ℕ, t < n / 2 → ∀ G : SimpleGraph (Fin n),
    G.edgeFinset.card = n ^ 2 / 4 + t → t * (n / 2) ≤ (G.cliqueFinset 3).card
```

| Requirement | Lean correspondence | Coverage |
| --- | --- | --- |
| Every order and every permitted excess | Natural numbers with strict inequality against natural division by two. Zero excess is immediate. At orders zero and one the premise is impossible. | Full |
| Every simple graph with the given edge count | `SimpleGraph (Fin n)` has exactly n available vertices. Adjacency is symmetric and irreflexive. `edgeFinset` uses unordered pairs. Division by four is applied after squaring. | Full |
| At least the required number of triangles | `cliqueFinset 3` consists of three-element vertex sets with all pairs adjacent. The lower bound is the product of t and the floor of n/2. | Full |

[ReferenceCheck.lean](ReferenceCheck.lean) assigns each exported theorem directly to its reference type.
The check also covers `JSP000840.erdos_1010.variants.rademacher` and
`JSP000840.erdos_1010.variants.erdos` independently of the single main target in the manifest.
See the [type and axiom log](logs/reference.log). There is no implication bridge or extra assumption.

## Proof review

[Reduction.lean](../JSP000840/Reduction.lean#L76) proves the stronger lower bound with at least the prescribed number of edges. It trims surplus edges and uses strong induction on the vertex count and then the excess. Deletion of a high-codegree edge removes at least one full unit of the required bound. At odd order the low-degree vertex step preserves the half-order.
[Structure.lean](../JSP000840/Structure.lean#L49) handles the remaining case by a maximum cut.
[Counts.lean](../JSP000840/Counts.lean#L110) accounts for six orderings per triangle and
[Cut.lean](../JSP000840/Cut.lean#L83) averages neighborhood cuts.
[Loss.lean](../JSP000840/Loss.lean#L130) controls missing cross edges incident to a chosen pair and those avoiding both endpoints.
[Arithmetic.lean](../JSP000840/Arithmetic.lean#L84) uses the local cut inequalities to bound the total loss.
The source uses no proof placeholders, added axioms, native decision procedures or graph enumeration.

## Reproduction and trust

The checked revision was the tip of `main` when cloned. The detached checkout was clean before and after the checks.
The [before](logs/before.log) and [after](logs/after.log) records cover all nine dependencies.
The build used a separate Linux x86_64 checkout on the same host, with an empty project build directory and the provided shared dependency cache. This is checkout isolation only. The toolchain and dependency cache were trusted. All dependency Git revisions matched [lake-manifest.json](../lake-manifest.json), including Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
The build and audit used a 300 second command timeout, with a CPU limit of 900 seconds per process and a file size limit of 2097152 shell blocks.

| Check | Result |
| --- | --- |
| Lean and Lake | Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`, Lake 5.0.0-src+5045d00 |
| [Preflight](preflight.json) | Exit 0, ready for target checks, no issues |
| [Clean lake build](logs/build.log) | Exit 0, 1284 jobs, no warnings |
| [GitHub Actions](https://github.com/lluiseriksson/jsp-000840-lean/actions/runs/48946672083) | Successful build and axiom check. GitHub annotated the checkout action's deprecated Node runtime. |
| [Automated run](result.json) | Exit 0, one of one targets, `standard_axioms_only`, stable inputs |
| Target commands | [Module build](logs/0000-0.log), [source check](logs/0000-1.log) and [declaration and axiom output](logs/0000-2.log) all exited 0. The source check emitted no output. |
| Kernel replay | Exit 0 for [all nine project modules](logs/modules.log) and [fresh replay of the root module and its imports](logs/replay.log). |

The exact main axiom output is

```text
'JSP000840.erdos_1010' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [audit script](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/skills/lean-verify/scripts/audit.py)
records `semantic_verdict` as `not_determined`. Its verdict is mechanical. The mathematical assessment above comes from comparing the statement, reference and proof. Kernel replay uses Lean's own kernel. No separately implemented checker or comparator was used.

The original [targets.json](targets.json) has SHA-256 `0294b88b5c786a0f4a5e62eb290e892f876c3bcae71ec0d4a85bf3478e49f4a4`.
The script normalized it to [manifest.json](manifest.json). The JSON files preserve the original temporary paths. The raw target logs are collected here by basename under `logs/`. The script path in the environment record is abbreviated to the awards checkout.

To repeat, follow the [build instructions](../README.md#reproduction) at the checked commit. Use a fresh clone, set `project.root` in a copy of the targets file to its absolute path, and use a separate output directory. With `SCRIPT` set to the pinned audit script, `TARGETS` to that copy and `OUT` to a new directory, run

```sh
python3 "$SCRIPT" preflight "$TARGETS" --out "$OUT/preflight"
lake build
python3 "$SCRIPT" run "$TARGETS" --out "$OUT/run" --lake "$(elan which lake)" --timeout 300
lake env leanchecker -v JSP000840
lake env leanchecker -v --fresh JSP000840
```
