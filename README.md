# Proof package: a lower bound on algebraic connectivity from eccentricity counts

This package accompanies the paper "A sharp lower bound on algebraic connectivity from the number of
vertices of large eccentricity". It contains a Lean 4 proof of both theorems and a numerical check on
small graphs.

| File | Purpose |
|---|---|
| `EccentricityBound.lean` | Lean proof of the bound and of the equality cases |
| `Axioms.lean` | Prints the final statements and the axioms they use |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned versions of Lean, Mathlib and its dependencies |
| `check.cpp`, `run_check.sh` | Numerical check on all connected graphs with 3 to 9 vertices |
| `expected/` | Output of the commands below |
| `SHA256SUMS` | Checksums of the files |

## Paper and Lean names

| Paper | Lean |
|---|---|
| D(G) | `EccBound.farVertices` (equal to the vertices with `3 ≤ G.eccent v`, by `farVertices_eq_eccent`) |
| f_n(k) | `EccBound.lowerBound` |
| second smallest Laplacian eigenvalue | `EccBound.lambda2` |
| Theorem 1 | `EccBound.algebraic_connectivity_bound` |
| Theorem 1, with Rayleigh quotients | `EccBound.rayleigh_bound` |
| the classes E(k, r) | `EccBound.Extremal` |
| Theorem 2 | `EccBound.equality_iff` |

`k` is the real number `|D(G)| / 2`, so it is a half-integer when `|D(G)|` is odd. The bound is proved
for all graphs on at least two vertices. In a disconnected graph every vertex belongs to D(G) and the
bound is 0.

## Checking the Lean proof

Install [elan](https://github.com/leanprover/elan), then run in this folder:

```
lake exe cache get
lake build
lake env lean Axioms.lean
lake env leanexport EccentricityBound -- EccBound.algebraic_connectivity_bound EccBound.rayleigh_bound EccBound.equality_iff > proof.ndjson
leanchecker --from-export proof.ndjson
```

The build must finish without errors. `Axioms.lean` must report only `propext`, `Classical.choice` and
`Quot.sound`. The last two commands export the
three theorems with everything they depend on (about 220 MB) and replay them in the Lean kernel from an
empty environment. The expected answer is `Lean default kernel accepts the solution`. The checker `con-ron`,
which comes with the same Lean toolchain, also accepted this export (34,372 declarations).

The versions are Lean 4.38.0-rc2 and Mathlib commit
`0388df2cc3f6166b1b91d4bbbeb6c975f608e860`.

## Running the numerical check

This needs a C++17 compiler and `geng` from [nauty](https://pallini.di.uniroma1.it/):

```
GENG=/path/to/geng ./run_check.sh
```

It checks 273,191 graphs in double precision and exits with an error if anything fails. It supports the
theorems but is not part of their proof.
