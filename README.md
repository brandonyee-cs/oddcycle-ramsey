# Lower bounds for multicolour Ramsey numbers of odd cycles

Lean 4 proofs of two `research solved` statements from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2ece0898`):

- `Erdos554.erdos_554.variants.lower_bound`: `n * 2^k + 1 ≤ R_k(C_{2n+1})` for `n, k ≥ 1` (Bondy–Erdős, Erdős–Graham).
- `Erdos556.erdos_556.variants.odd_lower_bound`: `4n - 3 ≤ R(C_n; 3)` for odd `n ≥ 3`.

`Challenge.lean` contains the definitions and statements copied verbatim (with `sorry`); `Solution.lean` proves
them. Only `propext`, `Classical.choice` and `Quot.sound` are used. Palomar's `lake comparator` (Lean kernel,
nanoda, con-ron) accepts the solution locally.

**Construction.** `2^(k-1)` blocks of `2n` vertices indexed by `Fin (k-1) → Bool`. Edges inside a block get colour
`0`; an edge between blocks gets colour `j+1` for the first coordinate `j` where the block indices differ. Colour
`0` has components of size `2n < 2n+1`; every other colour class is bipartite. Since the Ramsey numbers are infima,
the file also proves the multicolour Ramsey theorem for cliques to show the defining sets are nonempty.

**Build.** `lake exe cache get && lake build` (Lean v4.35.0, Mathlib v4.35.0).

**AI disclosure.** The proof was written with Claude Code (Anthropic) and reviewed by an independent AI reviewer;
see `formalization.yaml`.

License: Apache-2.0 (the statements are © The Formal Conjectures Authors, Apache-2.0).
