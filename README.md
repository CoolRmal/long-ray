# The long ray, formalized

[![Comparator](https://github.com/CoolRmal/long-ray/actions/workflows/verify.yml/badge.svg)](https://github.com/CoolRmal/long-ray/actions/workflows/verify.yml)

Lean 4 proofs of 33 statements about the long ray $\mathbb L_{\ge 0}=\omega_1\times[0,1)$ and its relatives.
They use only the axioms `propext`, `Quot.sound` and `Classical.choice`, and are checked with
[`lake comparator`](https://github.com/leanprover/comparator).

## A bundle over the open long ray with contractible total space

Problem 4.4 of M. Baillif, [*Non-metrizable manifolds and contractibility*](https://arxiv.org/abs/2308.03459)
(Appl. Gen. Topol. 26 (2025), 303–339), asks whether a locally trivial fiber bundle $p:E\to\mathbb L_+$ can have a contractible
total space $E$. Read literally, the answer is yes. Take

$$E=\{\gamma:[0,1]\to\mathbb L_{\ge0}\ \text{continuous, strictly increasing},\ \gamma(0)=0\},\qquad p(\gamma)=\gamma(1),$$

with the compact-open topology.

| Theorem | Statement |
| --- | --- |
| `risingPath_contractible_and_bundle` | $E$ is contractible, and $p$ is locally trivial with fiber $\mathrm{Homeo}_+[0,1]$ |
| `exists_bundle_contractible_total_space` | such a bundle exists |
| `no_bundle_with_compact_fiber` | it cannot exist when the fiber is compact |

**Limits.** The fiber here is infinite-dimensional. The case of fiber $\mathbb R^n$, which may be what the problem had in mind, is not settled here.
A literature search found no earlier answer, but that is not proof that there is none.

## 30 π-Base entries

These were listed as unknown in the [π-Base data](https://github.com/pi-base/data) of 15 December 2026.

| Space | Entries |
| --- | --- |
| [Long circle, S196](https://topology.pi-base.org/spaces/S000196) | 12 |
| [Altered long ray, S40](https://topology.pi-base.org/spaces/S000040) | 15 |
| [Long ray, S38](https://topology.pi-base.org/spaces/S000038), [open long ray, S153](https://topology.pi-base.org/spaces/S000153), [long line, S149](https://topology.pi-base.org/spaces/S000149) | 3 (weakly contractible) |

Each theorem name carries the space ID, and its docstring gives the property ID and value.

## What to read

Comparator checks that the proofs prove the statements in `Challenge.lean`. It cannot check that those statements
say what is intended. For that, read these two files:

- [`LongRay/Defs.lean`](LongRay/Defs.lean): all definitions of spaces and properties.
- [`Challenge.lean`](Challenge.lean): the 33 statements. Its `sorry`s are intended.

The proofs are in `LongRay/` and are collected in [`Solution.lean`](Solution.lean).

| File | Content |
| --- | --- |
| `Basic.lean` | $[0,x]\cong[0,1]$; countable and σ-compact sets are bounded; real functions are eventually constant |
| `Instability.lean` | the club argument behind the non-contractibility results |
| `Chart.lean` | coordinates, null-homotopies, the long line |
| `Bundle.lean` | the bundle, and the compact-fiber obstruction |
| `Circle.lean` | the long circle |
| `Altered.lean` | the altered long ray |

## Check it yourself

On Linux with [elan](https://github.com/leanprover/elan) and `bubblewrap` installed:

```bash
lake exe cache get
lake build LongRay Challenge Solution
lake comparator --paranoid
```

## Provenance

The mathematics, the Lean code and this text were written by Claude (Anthropic) at the request of the repository owner.
The proofs are machine-checked, but have not been peer reviewed.

## License

Released under the [Apache License 2.0](LICENSE).
