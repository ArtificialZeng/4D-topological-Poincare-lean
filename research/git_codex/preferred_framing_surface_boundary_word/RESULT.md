# Actual marked Hopf annulus and pants connectors: partial checkpoint

**The final theorem `sourceBoundary_abelian_null (s : Bool) : ActualCorrectedLongitudeAbelianNull.SourceBoundaryAbelianNull s` remains OPEN.** This packet proves a concrete geometric checkpoint on the SAME existing `GeneratorSeifertSurface.surfaceSet s`, for both signs, with the original outer loop and original basepoint unchanged. It does not assert a parent P, an ambient extension, a no-go theorem, preferred Kirby-pair recognition, Casson standardness or original theorem completion. Human expert NOT_REVIEWED; independent semantic review PENDING.

## Actual compiled geometry

`ActualSeifertBoundaryWord` lifts the existing outside graph and whole recognized local Hopf annulus into the literal quotient source surface. For `c = Circle.exp (BoundaryPeriodicLocal.phaseConstant s)`, it proves the full closed-port formulas at EVERY `z : Circle`:

```
sourceHopfAnnulus s (upperEnd z) = outsideGraph s (sourcePortBase false z)
sourceHopfAnnulus s (lowerEnd z) = outsideGraph s (sourcePortBase true (c*z⁻¹))
```

The lower formula uses the actual signed coordinate interchange, including BOTH coordinate conjugations in the negative case, plus the existing whole-port phase formula. No desired annulus compatibility, phase degree, winding or framing certificate is an input. The exact `c*z⁻¹` direction was proved, not presumed. The module supplies the whole `portCircleHomotopy` and its actual moving-basepoint path `annulusConnector`, from false-port phase1 to true-port phase c. `outsideGraph_outer` retains the already frozen original sourceBoundaryCircle pointwise.

`ActualPantsConnectors` constructs the following explicit paths in the ACTUAL original radius-three outsideBase (not the later radius-eight exterior base):

- α: real segment `3 → 5/4`, ending at false port phase1.
- β: `3 → 2 → 2+i → (-1+c/4)+i → (-1+c/4)`, ending at true port phase c. The scalar c is -1 for false sign and +1 for true sign.

Every closed segment is proved to remain in the actual closed radius-three disk and outside BOTH open hole disks. The endpoint formulas are checked against the actual sourcePortBase, not a replacement endpoint. `leftConnector` and `rightConnector` map those actual paths through the outside graph, with genuine endpoint casts; both start at the ORIGINAL `sourceBoundaryCircle s 0`. The local annulus connector has exactly their two port endpoints. No successful path-existence premise is used.

## Exact next unproved geometric relation

Only the marked pants boundary two-cell/word remains before the expected single commutator calculation. With these SAME α/β and the actual positive hole circles, construct a disk/polygon map through the actual outside graph whose boundary expresses the original outer circle as the two based hole loops in the correct order/direction. The paired-side and actual root-loop equations must be proved from that map; a pants homeomorphism or successful boundary-word relation must not be added as a premise. The current annulus then identifies the two port loops with opposite direction using its actual connector. Their based product becomes a commutator (with the actual Path/FundamentalGroup convention checked), so its abelianization is1.

No theorem `sourceBoundary_abelian_null` has been declared. No commutator word has yet been proved. The statement checked in `SourceBoundaryTarget` is exactly `∀ s : Bool, SourceBoundaryAbelianNull s`; it introduces no axiom or proof stub.

The real existing final consumer remains `ActualSeifertAbelianConsumer.lean:64`:

```
correctedLongitude_abelian_null_of_source_boundary (s : Bool)
  (hs : SourceBoundaryAbelianNull s) :
  Abelianization.of (correctedLongitudeElement s) = 1
```

That theorem is conditional on the still-open source fact. Its whole-source exterior embedding, actual radial boundary annulus and moving-basepoint transport are imported unchanged. No detector value replaces hs. Even completing hs would not by itself prove that an arbitrary raw parent P induces the required exterior map; the separate boundary restriction/naturality obligation remains. Nothing here changes the old raw trace contract or establishes a counterinstance to it.

## Actual validation and preserved failures

Official Lean4.35.0: SourceBoundaryTarget-001, ActualSeifertBoundaryWord-005, ActualPantsConnectors-002 and AuditSurfaceBoundaryWord-001 each exit0. The two final mathematical logs are empty. One module-index gate covers ALL126 new-owned declarations: 59+67, including private/generated names, standard3 only and no owned axiom/sorryAx/unsafe/partial/implementedBy. Its independent named exact checkpoint additionally checks the full port equations, whole homotopy and all three actual pointed paths. The gate prints the unchanged final source premise and conditional consumer; its marker explicitly says FINAL_ABNULL_OPEN.

All attempts remain:

- Precompiler tool invocation used the not-yet-created new scope as cwd and was rejected before any process ran; recorded in build/precompile-process-failure.txt.
- BoundaryWord001: namespace spelling, scalar cancellation, Circle conjugation and port-coherence rewrite errors. BoundaryWord002: remaining folded-port rewrite error. BoundaryWord003: clean first full-endpoint checkpoint. BoundaryWord004: interval simplification erased useful bounds and a dependent endpoint rewrite failed. BoundaryWord005: final clean annulus/homotopy/path source.
- PantsConnectors001: ball-membership simplification, ambiguous center name, folded Bool/interval casts. PantsConnectors002: final clean actual connector source.
- Audit001: clean ALL126/std3/safety/exactCP.

Receipts preserve actual command/cwd/process times/source before-and-after hashes/source snapshots/log/env/object hashes. Only new modules were compiled; no ancestor or old bank was rebuilt. No Git/state/UI or new model operation occurred. Compile receipts rely on the same shared fixed local dependency objects, not a new independent clean build. The declaration count is gate coverage, not progress or novelty.
