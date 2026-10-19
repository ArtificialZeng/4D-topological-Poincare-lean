# Actual perforated exhaustion → original puncture regular family

Task: CX-PERFORATED-EXHAUSTION-INTERIOR-COVER. Author: Codex.

The new geometric statement uses an actual compact exhaustion `K`, actual
carriers `D n`, and a finite selected subfamily of the original global closed
holes at each stage. From
`K (n+1) \ (union of stage holes) ⊆ D n`, it constructs an open neighborhood
inside `D n` for every point outside all global holes. Neither global local
finiteness nor carrier monotonicity/closedness is needed for this implication.

The actual regular-family consumer then takes increasing carriers and their
original compatible regular representatives. It uses the already-proved
interior gluing (102327a0), and the actual original-puncture whole-hole push-off
(2da3633f). Its endpoint has range in `Ω = ⋃ n, interior (D n)`. Co-restricting
that open embedding to the actual open set Ω and composing the glued family
produces a `RegularFamily (Parameter ⦋0⦌) P Q` on the original puncture
`P = ({p}ᶜ : Set M)`. The stage evaluation formula remains explicit.

The final adapter consumes `WholeOldRepresentativeAgreement` for the actual
regular/formal stage representatives. It derives, rather than assumes, the
needed regular restriction-germ equalities. It is an API adapter, not a second
independent mathematical achievement.

## Actual terminals

Namespace `LashofPerforatedExhaustionInteriorCover`:

- `exists_stage_open_neighborhood`
- `hole_compl_subset_iUnion_interior`
- `exists_original_puncture_regular_family_of_stages`
- `exists_original_puncture_regular_family_of_whole_old_stages`

The global complement of arbitrary closed holes need not be open. This proof
never asserts that it is open. The output is obtained through Ω and the actual
open-embedding push-off endpoint. Local finiteness/disjoint double charts are
used only by the actual existing push-off theorem.

## Inputs still to construct upstream

An actual infinite stage sequence, its increasing carriers, actual whole-old
compatibility, the stated stagewise perforated exhaustion cover, and a single
original globally locally finite separated double-chart family are inputs.
This module does not construct them, globalize the formal homotopy, prove
smoothing, DET, or the original Poincare theorem.

The carrier cover is elementary compact-exhaustion topology. Its project
consumer is the punctured-domain step of the existing Lashof p.309 construction;
this module claims no new interpretation of the deep smoothing theorem.

## Reproduction

All builds use official Lean 4.35.0. Existing producer banks stay read-only.
Two old import chains had incomplete first namespace providers. The two prepare
scripts create an ignored local union of the *existing, unchanged* module
artifact bundles under their original names. No module is renamed, source
copied or producer rebuilt; provider order is the order in `environment.json`.

Run in this directory:

```
python3 prepare_compatibility.py
python3 prepare_mathlib_compatibility.py
python3 compile.py PerforatedExhaustionInteriorCover.lean PerforatedExhaustionInteriorCover
python3 compile.py PunctureStageRegularGlobalization.lean PunctureStageRegularGlobalization
python3 compile.py WholeOldPunctureRegularGlobalization.lean WholeOldPunctureRegularGlobalization
python3 compile.py Audit.lean Audit
```

`verification.json` records the successful exact-source receipts. Earlier failed
import-development attempts remain in `evidence`; they are not accepted builds.
The audit has four terminal queries, each on standard `propext`,
`Classical.choice`, `Quot.sound` only. Author verification is not a claim of
human semantic acceptance or completion of the original theorem.
