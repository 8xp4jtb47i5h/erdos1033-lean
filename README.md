# Erdős Problem 1033: `h(n) ≥ 3n/2` fails, in Lean 4

Let `h(n)` be the largest number such that every graph on `n` vertices with more than `n²/4` edges
has a triangle whose degree sum is at least `h(n)`
([Erdős Problem 1033](https://www.erdosproblems.com/1033)). Erdős asked whether `h(n) ≥ 3n/2`.
This repository proves the negative answer as stated in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/1033.lean`):

- `Erdos1033.erdos_1033.variants.three_halves`: it is not true that every graph on `n` vertices
  with `n² < 4 |E|` has a triangle `t` with `3n ≤ 2 Σ_{v ∈ t} deg v`.

## The witness

`G` has 61 vertices. It is the blow-up of the graph `H` on `{0, …, 6}` with edges

```
01 02 04 05 12 23 26 34 36 45 46
```

in which vertex `i` of `H` becomes an independent set of size `13, 6, 11, 7, 11, 6, 7` (for
`i = 0, …, 6`), and two vertices of `G` are adjacent exactly when their parts are adjacent in `H`.

- `G` has `931` edges, and `61² = 3721 < 3724 = 4 · 931`.
- The degrees in the seven parts are `34, 24, 33, 29, 33, 24, 29`.
- `H` has four triangles (`012`, `045`, `236`, `346`), and each has degree sum `91`. Since the
  parts are independent, every triangle of `G` lies over a triangle of `H`, so every triangle of
  `G` has degree sum `91`, and `2 · 91 = 182 < 183 = 3 · 61`.

The witness was found by a computer search over blow-ups of small graphs. It is not the
Erdős–Laskar construction cited in Formal Conjectures, which gives the asymptotically stronger
bound `h(n) ≤ 2(√3 − 1) n + O(1)`. The asymptotic question itself is the main statement
`erdos_1033`, which has a separate formal proof
([PALOMAR-2026-11-03-000006](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-03-000006)).

## The proof

1. Every vertex degree is checked by `decide` (`degree_eq`). Summing the degrees and using the
   handshake lemma gives `931` edges (`card_edgeFinset`).
2. A 3-clique `{a, b, c}` of `G` maps to three pairwise adjacent parts of `H`. The bound on the
   degree sum over all triangles of `H` is checked by `decide` on `Fin 7` (`triangle_H`).

## Repository map

- `Challenge.lean`: the statement, copied verbatim from Formal Conjectures. This is the file to
  audit.
- `Solution.lean`: the same statement, proved.
- `E1033/Proof.lean`: the witness graph and the proof.
- `comparator.json`: the declaration that `lake comparator` checks against `Challenge.lean`.
- `formalization.yaml`: provenance, authorship, automation and review information.

## Build and check

```bash
lake exe cache get
lake build
scripts/verify-comparator.sh
```

## Provenance

The Lean code and the witness were produced by an AI agent (Claude Opus 5.5, in Claude Code) under
the direction of the maintainer. They have been checked by the Lean kernel and Comparator, not
reviewed line by line by a human. See `formalization.yaml`.

## Licence

Apache License 2.0. See `LICENSE`.
