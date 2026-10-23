# Same original round-disk/lens images

Task: `CX-ACTUAL-ROUND-LENS-IMAGE-TRANSPORT` (integration `200b28cb0`). Proof author: `/root/original_clearing_milestone_review`, operating here as author rather than independent reviewer. Author scope only: `research/git_codex/actual_round_lens_image_transport/`.

## Actual proved interface

For arbitrary `X : Type`, arbitrary `β : ℂ → X`, and `α : ℂ → WholeWhitneyCollar.Plane` with only

```lean
EqOn α ActualRoundLensSource.roundLensFormula (closedBall (0 : ℂ) 1)
```

we prove both full image equalities:

```lean
roundDiskMap β α '' sphere (0 : ℂ) 1 =
  β '' (planeCoordinates ⁻¹' frontier lens)

roundDiskMap β α '' ball (0 : ℂ) 1 =
  β '' (planeCoordinates ⁻¹' interior lens)
```

Namespace: `Poincare4D.ActualRoundLensImageTransport`.

- `roundBoundaryImageTarget_holds` / `actual_round_boundary_image`.
- `roundInteriorImageTarget_holds` / `actual_round_interior_image`.

No topology, continuity or injectivity of β is required. No alternate disk, favourable parameterization, boundary-matching condition or smooth corner clock is supplied.

## Reuse and proof

The initial search of the actual round-lens supplier, round transport and relevant boundary modules found the existing surjection and interior iff, but no exact full image equality for the actual `roundDiskMap` consumer. The proof reuses `ActualRoundLensSource.roundLensFormula_surj` and `roundLensFormula_interior_iff` from C2's source comparison `0d80b748c2fcff692c7b88079ed5c31b8b0818d9`. It does not rebuild the homeomorphism or circle injection.

Since the actual lens is closed, membership in its frontier is membership in the lens together with failure of interior membership. On the original closed unit disk, the proved interior iff therefore identifies the entire unit sphere, including its two corners, with the lens frontier. Surjectivity proves the reverse image inclusion in both cases. `roundDiskMap_image_of_formula_image` then uses the literal coordinate equivalence and the same arbitrary β to transport the equality.

The optional full closed-disk image theorem was not added: the proof consumes the existing closed-disk surjection directly and the requested consumer only needs frontier/interior.

## Real consumer and scope

These equalities allow the root's actual native whole-boundary chart to replace `roundDiskMap Bnew.beta α '' sphere` by the complete original `Bnew.beta` lens-frontier image, and transfer the already proved clearing disjointness to the literal lens interior. They do not alter Bnew, the moved map, chart or source parameterization.

This is an elementary image-transport result needed by the actual geometric assembly. It is not a new embedded disk, framing correction, Whitney move, DET, Casson standardness or full Poincaré proof.

## Verification

Frozen target: `RoundLensImageTarget-002.json`, recorded before Core. Exact raw consumers and all-owned std3/safety checks are in `RoundLensImageRaw.lean` and `AuditRoundLensImage.lean`. Final actual receipt bindings are recorded in `VERIFICATION.json`.

Historical attempts are retained: Target001 lacked the namespace opening for the existing `planeCoordinates`; Core001 compiled with the deprecated name `mem_diff`, corrected to `mem_sdiff` in Core002. Neither change altered the mathematical target. Existing source banks and other author scopes are unchanged.

Final author gate: `AuditRoundLensImage-001.json` exited 0, exact target/raw equality and all-owned safety PASS. ALL 11, private 0, generated 1; all axiom closures are within propext/Classical.choice/Quot.sound. The five current modules compiled with zero warnings. `verify_recorded_evidence.py` checked 56 source/receipt/object/import bindings successfully. This is author validation, not independent mathematical review.
