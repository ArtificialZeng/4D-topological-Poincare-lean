# Source audit of the exact new PoincareConjecture URL

Audit date: 2026-10-16. Repository: <https://github.com/frenzymath/PoincareConjecture>.
The local shallow snapshot is `PoincareConjecture/` in this directory. Both
`git ls-remote` and the completed clone identify `main`/`HEAD` as
**`62db01af9388dc1d9b56b66d6674f4c09b2318a2`** (2026-10-05).
This is the exact newly supplied URL, not an assumed alias for an older repository.

## What the endpoint actually says

The independent Mathlib-only
[`PoincareConjecture/Statement.lean:13–24`](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareConjecture/Statement.lean#L13-L24)
fixes the manifold model to `EuclideanSpace ℝ (Fin 3)` and the target to the
unit sphere in `EuclideanSpace ℝ (Fin 4)`. It states:

* compact, Hausdorff, second-countable, simply connected **smooth three-manifolds**
  are diffeomorphic to that standard three-sphere;
* the corresponding **topological three-manifolds**, without an original smoothness
  assumption, are homeomorphic to it.

`Comparator/Challenge.lean:11–22` repeats these dimension-fixed statements.
There is no variable `n` in either endpoint. The occurrence of `Fin 4` describes
the ambient Euclidean space of **S³**, not a four-dimensional Poincare theorem.
Targeted searches found no higher-dimensional Poincare, Freedman, Casson-handle,
or h-cobordism recognition theorem in this production tree. The Smale matches
inspected concern the 1959 diffeomorphism theory of S² or Palais–Smale analysis;
they do not establish Poincare in dimensions ≥5.

The production
[`PoincareLib/Topology/Manifold/Poincare.lean:21–29`](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Topology/Manifold/Poincare.lean#L21-L29)
does expose the two endpoint proofs with no predecessor-service argument.
The name `Skeleton` therefore does **not**, by itself, show that these are merely
conditional wrappers. `Final/Providers.lean:73–113` supplies a normalized metric,
one calibrated surgery flow, extinction and reconstruction inputs; `:121–126`
assembles the smooth theorem and the compatible-smoothing topological passage.
This is a source-contract inspection, not an independent verification of every
analytic or geometric proof below those suppliers.

## Placeholder and dependency checks

A nested-comment/string-aware lexical scan of **23,560 Lean files** found exactly
two code occurrences among `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`,
and `extern`: the two deliberate challenge proof placeholders at
`Comparator/Challenge.lean:27,30`. No such code token was found in the production
library or solution. See `code-token-scan.json`; the broader raw search is
`placeholder-scan.txt` and includes many harmless prose matches.

The static local import closure of the production endpoint contains **23,554
modules**, with no unresolved local import and no scanned placeholder token in
that closure (`endpoint-import-closure.json`). This lexical/import result is
**not** a replacement for `#print axioms`, statement comparison, or a kernel run:
dependency axioms, imported instance meaning and proof correctness require the
actual pinned environment.

The repository pins Lean **4.33.1**, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, Comparator
`3927ad383f208ae977c340a91c48ac9b497d2097`, and lean4export
`15f6055e299ad5b89345e533cc2192f4cc00f659`.
`Comparator/config.json:4–10` selects both independent endpoints, permits only
`propext`, `Classical.choice`, `Quot.sound`, and enables Nanoda. The HEAD commit
message reports an author run of 32,265 build jobs and both kernels. Conversely,
`Comparator/README.md:53–62` explicitly distinguishes import preparation from a
fresh run and points to an earlier verification report and memory-order patch.
**This audit did not run the full build, Lean endpoint axiom queries, Nanoda or
Comparator. No independent full-library PASS is claimed.**

## Provenance and useful four-dimensional reuse

[`MODIFICATIONS.md:3–26`](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/MODIFICATIONS.md#L3-L26)
states that the delivered `PoincareLib` was copied from the distinct source
`frenzymath/Poincare-Conjecture@432c38f2aa5a30efb13871292d17b4a3309a496a`.
`NOTICE:3–18`, `MODIFICATIONS.md:48`, and its file-by-file historical ledger
explicitly credit DifferentialGeometry/qinz1yang and other developments, with
adaptations or partial extraction. Thus these projects share substantial
infrastructure; treating them as wholly independent completed foundations would
overcount the evidence. No inspected README/notice/source attribution establishes
the claimed Peking University team identity; the HEAD commit author is Axel Delaval.
That is not proof of any contributor's institutional affiliation.

Concrete source-level reuse candidates include:

| Module / actual declaration | Scope and possible use |
| --- | --- |
| `Topology/Homotopy/Hurewicz/HurewiczInjectivity.lean:19–25`, `Poincare.Topology.homotopyGroupSingularHomologyMap_injective` | Arbitrary path-connected `TopCat`, degree `n+2`, with lower homotopy groups trivial. Genuine general homotopy/homology infrastructure, subject to dependency and version checking. |
| `Topology/CWComplex/Construction/CWHomotopyExtension.lean:25–36`, `exists_cw_skeleton_homotopy_extension` | Arbitrary relative CW stage and arbitrary target; actual extension preserving the old skeleton and initial map. Useful if an actual CW presentation is available. |
| `Topology/CWComplex/Construction/{CWCellPasting,CWHomotopyPasting,CWTransport}.lean` | Candidate relative-cell construction and transport infrastructure; inspect contracts individually before importing. |
| `Topology/CWComplex/ThreeDimensional/CWThreeHomotopyEquivalence.lean:29–43` | Explicitly **three-dimensional** CW equivalence theorem, with a ≤3 skeleton and π₁, π₂ and π₃-map conditions. It is not a general Whitehead/CW-type theorem for punctured four-manifolds. |
| `Topology/Manifold/Smoothing/Compatible.lean:30–40` | Actual three-dimensional Hamilton–Cairns smoothing chain. It cannot be generalized to arbitrary topological four-manifolds by changing `3` to `4`. |

The two three-dimensional Poincare endpoints may be useful for three-dimensional
boundary/link recognition, provided their **own** hypotheses are independently
established. They do not supply the four-dimensional Casson-handle, controlled
infinite shrinking, relative attachment/framing, or Euclidean-interior recognition
steps still missing from the current project. This repository improves the pool
of possible reusable infrastructure; it does not establish that the requested
complete topological four-dimensional formalization is now near completion.

The snapshot was not modified, and none of the frozen main 135 modules, original
references, `sources/`, or finite-tower research sources was edited in this audit.
