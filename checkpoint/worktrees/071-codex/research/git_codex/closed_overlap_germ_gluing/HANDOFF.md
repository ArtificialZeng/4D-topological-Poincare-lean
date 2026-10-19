# CX-CLOSED-OVERLAP-GERM-GLUING handoff

Author: Codex. Branch `agent/codex`.
Proof commit: `9f27734fdd99034f135698a627729bafef4de981`.
Status: AUTHOR_COMPILED_CANDIDATE; independent assembled semantic review pending.

## Delivered

1. Original regular uniform germs on closed X,Y in a normal source glue
   uniquely from equality of original restrictions to X ∩ Y.
2. The identical conclusion for the actual formal ambient tangent germs,
   retaining arbitrary topological parameter P, original base evaluations,
   whole zero section and physical tangent points.
3. `LashofRegularClosedSSet.restriction_isPullback` and
   `LashofFormalClosedSSet.restriction_isPullback` certify the literal original
   restriction squares as strict categorical pullbacks.
4. Unique pasting of arbitrary simplicial maps and exact pasting of entire
   compatible homotopies, with original restriction equations.
5. `LashofDifferentialClosedGluing.differential_gluedGerm` identifies
   differentiation of the original glued regular germ with gluing its actual
   formal differentials. `exists_compatible_union_maps` and
   `exists_compatible_union_homotopies` retain these equations for the whole
   maps/cylinders. Only the existing differential's parameter compact-Hausdorff
   and source metrizability conditions are required for this last step.

No global representative-overlap equality, pre-existing glue, lifting theorem,
comparison equivalence or relative realization is supplied as a hypothesis.
The only compatibility is the actual restriction equality on X ∩ Y.

## Validation

Seven accepted modules, official Lean 4.35.0, seven final exit-zero receipts,
zero warnings, 24 public axiom queries. Every query uses only `propext`,
`Classical.choice`, `Quot.sound`. Exact current-source SHA-256 values, final
receipt paths and logs are in `author-verification.json`. `environment.json`
and each receipt record the actual toolchain and inherited object banks.
No full-bank rebuild or repeat peer audit was performed. Earlier failing
build snapshots remain as development history and are not acceptance evidence.

## Sources and reuse

Mathlib `IsClosed.nhdsSet_inter_eq` supplies the normal separation fact; the
local adapter only extracts open neighborhoods inside original domains.
Existing `RegularFamilyUnion.exists_glue_union`, actual closed-parameter
bundle-map pasting, pullback composition, and union extensionality are reused.
The actual differential and its original restriction naturality are reused
from `aea05880f799f6182ff535f4c8a332372f64afe8`.
No new DS046 proof was produced or credited: the preflight packet located an
existing Mathlib result. Formal rebasing also only composes existing APIs.

## Downstream boundary

This is the closed-overlap sheaf/pullback and exact differential-compatibility
input for higher-index whole attaching comparison. It does not by itself
prove index-two/three differential equivalence. Next prove the appropriate
original piece/overlap comparisons and actual restriction fibration or
homotopy-pullback hypotheses, then apply a correct descent argument.
In particular arbitrary closed regular restrictions have not been proved
fibrations here. Preserve the original thin hemisphere/equator carriers.

The full Freedman four-dimensional topological Poincare theorem remains
unproved in this repository. Nothing was pushed; only this exclusive scope
was changed and committed.
