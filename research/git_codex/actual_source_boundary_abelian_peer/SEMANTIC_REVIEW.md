# Source-boundary abelianization semantic review

**PASS, limited to the two stated terminal theorems.** No concrete semantic defect or worker repair request was found.

Candidate: `c2f939ca3010774b9ef5a7a68841d59013ff2342`, supplied by root; no Git operation was performed. Reviewed scope: `../preferred_framing_pants_boundary_cell`, all 11 mathematical modules. Frozen annulus/connector dependency: `15d2bcb897fa535f8d037bc664c70f666bbda043`.

The reviewer authored unrelated native cancellation geometry, including the p-axis and p-inner-angular-exit work, and previously reviewed detector/character suppliers. The reviewer did **not** author these 11 modules, the original target, or their pants/annulus implementation. This is an independent implementation-level semantic peer review, not a human expert review. **Human expert: NOT_REVIEWED.**

## Exact scope and findings

1. **Original surface, circle and basepoint retained.** `actual_corrected_longitude_abelian_null/source/ActualSeifertAbelianConsumer.lean:16,22,68` defines the source circle in the original `GeneratorSeifertSurface.surfaceSet s`, its mapped `baseCircleLoop`, and `SourceBoundaryAbelianNull s := Abelianization.of (sourceBoundaryElement s) = 1`. `ActualPantsBoundaryCell.lean:20–25,83–99,110–140` keeps the basepoint `sourceBoundaryCircle s 0` and proves the full Circle/AddCircle loop identification, including endpoint casts. This is not a replacement surface or a circle chosen only by its character value.

2. **Actual pants relation, with correct orientation/order.** `PinnedRoundPants.lean:12–21,50–60` gives the literal radius-3 complex disk with radius-1/2 holes at ±3/2; the outer circle uses `z`, the holes use `conj z`. `PinnedPantsSemicircles.lean:125–234` proves the semicircle/central-strip path decomposition and explicitly rewrites `FundamentalGroup.mul_def`: multiplication represents reversed path concatenation. `PinnedPantsBoundaryRelation.lean:31–47,102–118` therefore proves the based relation `x 0 * x 2 * x 1 = 1`, rather than assuming a presentation or silently changing order.

3. **The half-domain argument supplies genuine topology.** `PinnedPantsGeometry.lean:100–203,247–296,321–369` constructs the radial annulus homotopy equivalences and literal half-domain homeomorphisms. `PinnedPantsRetractions.lean:16–47,49–69,106–188` supplies actual normalized contractions/translation homotopies; `:190–238` computes the two half-loop images. `PinnedPantsCircleTransport.lean:113–122` uses the already existing Circle fundamental-group isomorphism only after the actual boundary inclusion is proved bijective on fundamental groups. `PinnedPantsCircleInversion.lean:39–54` proves inversion on the literal exponential loop. No desired boundary relation, degree or successful homotopy is an input. Reference reuse is explicitly credited in `PROVENANCE.md`.

4. **The map and all three transports really land in the old surface.** `ActualPantsBoundaryMaps.lean:15–69` maps the actual pants by multiplication by 2/3 into the original `outsideBase`, proving membership. The outer radius is 2 and hole radii are 1/3; the whole homotopies `:122–164` move them to the original radius-3 rim and radius-1/4 ports, retaining clockwise hole parametrizations. `:166–172` identifies the outer map pointwise with the original source circle. Composing with `outsideGraph` gives maps into the unchanged quotient-defined `surfaceSet s`.

5. **Moving basepoints and the Hopf phase are accounted for.** `ActualPantsBoundaryTransport.lean:11–60`, `PinnedPantsCircleTransport.lean:16–53`, and `PantsBasedComposition.lean:20–46` prove conjugation independence only in a commutative target, homotopy naturality with the actual basepoint track, and composition with mapped connectors/casts. `ActualPantsBoundaryCell.lean:47–81` uses the frozen actual whole Hopf annulus endpoint `c*z⁻¹`, removes the constant rotation by an actual domain homotopy, then cancels the two clockwise port classes in the abelianization. The old supplier `ActualSeifertBoundaryWord.lean:123–148,197–211` supplies the actual whole endpoint/homotopy for both signs. No based equality is inferred from an untracked free homotopy.

6. **The original corrected consumer is genuinely discharged.** `ActualPantsBoundaryCell.lean:101–108,143–162` maps the pants relation into the same source abelianization, transports its three circles, cancels the port factors, and supplies the unchanged consumer at `ActualSeifertAbelianConsumer.lean:74`. That consumer uses the actual source-surface map and radial boundary annulus in the original `Exterior (oneSign s)`, transports its moving basepoint and applies the existing corrected-loop cast. The resulting element is the actual canonical corrected mark (`ActualLongitudeCharacter.lean:127–147`), not merely a detector-kernel surrogate.

## Terminal types and evidence

```lean
Poincare4D.PreferredFramingPantsBoundaryCell.sourceBoundary_abelian_null :
  ∀ s : Bool, Poincare4D.ActualCorrectedLongitudeAbelianNull.SourceBoundaryAbelianNull s

Poincare4D.PreferredFramingPantsBoundaryCell.correctedLongitude_abelian_null :
  ∀ s : Bool,
    Abelianization.of (Poincare4D.PreferredFramingTraceObligation.correctedLongitudeElement s) = 1
```

The only terminal input is `s : Bool`, covering both original signs. The intermediate round-pants relation is stronger than an abelianized relation, but the terminal source/longitude claims are **only abelianization nullity**.

Read the existing official Lean 4.35 receipts `build/ActualPantsBoundaryCell-004.json` and `build/AuditPantsBoundaryCell-001.json`, both actual exit 0. Read the audit implementation and log: all 371 declarations owned by the 11 modules, including private/generated declarations, are covered; transitive axioms are limited to `propext`, `Classical.choice`, `Quot.sound`; owned axioms, unsafe/partial declarations and `implementedBy` are rejected. Exact terminal types and the original target bodies are printed. The 11 currently reviewed source files were byte-compared with their existing successful build snapshots and all matched. No Lean run, old-bank rebuild, Git, state, UI, extra model, or dependency hash census was performed for this peer review.

Recorded existing identities: terminal source SHA256 `fbe1d7b9eb5a478aa3caebc60136944422ee66c2e44a90b9a68551971b54b5fd`; gate log SHA256 `601c4a625894b73118bed5b6f3765b6c8b6928ada8a31d4264b1c18efab5dac3`; manifest SHA256 `4272ce7ddeb83ea67be8db4c06ef5ef00b9e333d951e32734ffa51fc0ddf3547` (from the frozen records, not a new hash-bank audit).

This PASS does not assert fundamental-group triviality, an ambient or arbitrary-parent extension, a peripheral longitude–meridian power relation, preferred Kirby framing, a no-go theorem, or Casson-handle standardness. Those are outside the two reviewed terminal claims.
