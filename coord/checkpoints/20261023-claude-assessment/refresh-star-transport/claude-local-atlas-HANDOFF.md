# HANDOFF — CL-ACTUAL-CORRECTED-FINITE-ATLAS

Status: **DONE.**
- ACK `de103627c`, freeze `230343ac2`, proof `23a1f4c23`; this handoff commit follows.
- The frozen full target is proved, with std3 axioms, through `@exactRaw`.
- Gate ALL156 (7 owned modules), zero warnings; 7 official receipts, all `-001`.
- No new premise. No producer was found missing at checkpoint (b).

## Consumer API

Import the objects in `objects/`. `LEAN_PATH` = this scope's `objects`, then root's
`actual_corrected_attachment_boundary` environment (35 entries); see `environment/environment.json`.

- `Poincare4D.ActualCorrectedFiniteAtlasProof.correctedFiniteAtlasTarget_holds : correctedFiniteAtlasTarget` gives,
  for every point of `CorrectedNext sign count childSign`, a chart `Compatible` with root's `retainedBoundary`.
- `…Proof.chartedSpace sign count childSign` (`@[instance_reducible]` def; use it with `letI`).
- `…Proof.manifoldBoundary_eq`: `(𝓡∂ 4).boundary (CorrectedNext …) = ActualCorrectedAttachmentBoundary.retainedBoundary …`.
- `…Proof.manifoldInterior_eq`, `…Proof.isManifold_zero`, `…Proof.secondCountableSpace`, and `…Proof.consequences`
  (the three facts bundled).
- Checkpoint (b), reusable for later seam work, in `Poincare4D.ActualCorrectedFiniteAtlasCommon`:
  - `CommonAdjunction`, `commonOldMap` and `commonNewMap`, with `isOpenEmbedding_commonOldMap/NewMap`;
  - `common_boundary_iff` (the whole source against `retainedBoundary`) and `rim_open_neighborhood`;
  - `cell_mem_retained_iff` and `lower_mem_retained_iff`.
- In `Poincare4D.ActualCorrectedFiniteAtlasParent`:
  - `explParentCoordinates negative`, the 4D inward-collar coordinates on the EXPLICIT periodic tube, with
    `explParentCoordinates_mem_boundary_iff` (boundary ↔ `time = 0`) and `explParentCoordinates_zero`;
  - the common box (`rho`, `CoordC`), `parentNewMap`, `parentNewMap_mark` and `parent_boundary_iff`.
- In `Poincare4D.ActualCorrectedFiniteAtlasChild`: `windowTwist` with `windowTwist_mark`, `childTwistedMap_mark` and
  `childTwisted_boundary_iff`.

## Pitfalls for successors

- `ChildAway`-style helpers whose only dependence on `count` is through `childSign` must take `{count}`. Otherwise
  `count` becomes an explicit first argument (probe 009).
- The `Circle` coercion blocks `rw` inside `↑(c ^ m) * w`. State the lemma at the `Circle` level (`twistFactor_mark`)
  and rewrite there (probe 006).
- The explicit tube points agree by `rfl` across `ExplicitPeriodicTube.interiorTube`/`tube`,
  `ExplicitProtectedTube.tube` and `ExplicitFiniteGeneratorTubes.oldTube` (proof-irrelevant subtypes). The OLD chosen
  tube agrees with none of them.

## Not done / remaining

This is the topological finite corrected-attachment manifold-with-boundary structure only. It does not give:
- the piecewise-smooth mapping cylinder, annular shadows or a Kirby zero-framing;
- the full actual Stage, Lemma 4.3/4.4, DET, the product or the original theorem.

No push. No other model, agent or account was used.
