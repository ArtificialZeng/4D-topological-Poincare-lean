# Original spatial germs on a closed overlapping cover

This scope proves descent of the original regular and formal uniform spatial
germs across two closed subsets of a normal source. The overlap may be nonempty.
Equality of the original restricted germs on X ∩ Y is sufficient. The output
is a unique original germ on X ∪ Y whose restrictions are exactly the two
inputs. Parameters remain arbitrary topological spaces.

The regular and formal simplicial complexes therefore give actual categorical
pullback squares of the original restriction maps. Arbitrary simplicial maps
and whole compatible homotopies paste, with exact restriction identities.
These are the sheaf inputs needed for the higher-index attaching comparison;
a strict pullback alone does not establish weak-equivalence descent.

## Construction and provenance

`OverlapNeighborhoods` only adapts the existing Mathlib theorem
`IsClosed.nhdsSet_inter_eq` to actual open neighborhoods inside the original
representative domains. The normal-separation mathematics was already in
Mathlib (`Topology/Separation/Regular.lean`); no new separation proof is claimed.
The preflight packet at integration's
`coord/dispatch/deepseek-overlap-neighborhoods/BRIEF.md` identified this reuse,
and no overlapping DeepSeek proof task was dispatched.

`RegularClosedGluing` extracts the actual agreement neighborhood from original
germ equality and consumes `RegularFamilyUnion.exists_glue_union` after
shrinking the spatial representative domains. Uniqueness consumes the existing
union extensionality theorem.

`FormalClosedRebase` transports original bundle-map representatives through
actual pullbacks and open total-space inclusions. Its rebase construction
composes existing `rebaseRepresentative` and `pullbackCompositionGermEquiv`.
`FormalClosedGluing` shrinks the two open spatial neighborhoods to a closed
cover of their union and consumes the already proved
`HornSpatial.glue_finite_closed_representatives`. Actual ambient tangent points,
zero sections and the original whole parameter are retained. No compactness
assumption on the parameter is introduced.

The simplicial modules use uniqueness to establish naturality and the actual
`CategoryTheory.IsPullback` universal property. This is a direct formal sheaf
argument for the existing Lashof regular/formal germ definitions; no new
geometric theorem or new claim about Freedman's proof is being attributed to
these topological steps. The downstream comparison source is Lashof's Aarhus
notes, printed p.306, as recorded with the existing `GeneralComparison`.

`DifferentialClosedGluing` additionally proves that differentiating the
original glued regular germ equals gluing the two actual formal differentials.
Original simplicial maps and whole homotopies paste compatibly with this exact
differential. The parameter compact-Hausdorff and source metrizability conditions
are precisely the pre-existing conditions of the actual differential, and do
not weaken the arbitrary-parameter gluing results.

## Validation

`author-verification.json` identifies the seven accepted source files, exact
SHA-256 values and final official Lean 4.35.0 receipts. All seven compile with
exit 0 and zero warnings. All 24 public axiom queries report only `propext`,
`Classical.choice`, `Quot.sound`. No new mathematical axiom or placeholder is
used. Development failures are retained in numbered build snapshots; only
the seven final receipts named in the manifest are acceptance evidence.
`diagnostics/Probe.lean` is an unimported API discovery probe, not an accepted
proof module. Object caches are excluded from Git.

Reproduce in this order using the recorded inherited object banks:

```sh
python3 research/git_codex/closed_overlap_germ_gluing/compile.py research/git_codex/closed_overlap_germ_gluing/OverlapNeighborhoods.lean OverlapNeighborhoods
python3 research/git_codex/closed_overlap_germ_gluing/compile.py research/git_codex/closed_overlap_germ_gluing/RegularClosedGluing.lean RegularClosedGluing
python3 research/git_codex/closed_overlap_germ_gluing/compile.py research/git_codex/closed_overlap_germ_gluing/FormalClosedRebase.lean FormalClosedRebase
python3 research/git_codex/closed_overlap_germ_gluing/compile.py research/git_codex/closed_overlap_germ_gluing/FormalClosedGluing.lean FormalClosedGluing
python3 research/git_codex/closed_overlap_germ_gluing/compile.py research/git_codex/closed_overlap_germ_gluing/RegularClosedSSet.lean RegularClosedSSet
python3 research/git_codex/closed_overlap_germ_gluing/compile.py research/git_codex/closed_overlap_germ_gluing/FormalClosedSSet.lean FormalClosedSSet
python3 research/git_codex/closed_overlap_germ_gluing/compile.py research/git_codex/closed_overlap_germ_gluing/DifferentialClosedGluing.lean DifferentialClosedGluing
```

## Remaining consumer obligation

For index-two/three attaching comparison one still needs the correct original
piece/overlap comparisons and fibration or homotopy-pullback hypotheses before
using descent. Arbitrary closed regular restrictions have not been proved
fibrations by this scope. In particular the thin hemisphere/equator carriers
must be preserved and cannot be replaced silently by a full ambient disk.
The final four-dimensional topological Poincare formalization remains open
in this repository; this is not a claim that the mathematical theorem is open.
