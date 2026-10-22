# Original whole-collar isolation from the fixed first sphere

Status: **PROVED, exact frozen raw target**. This is a real neighborhood zero-set proof for the already selected original collar. It does not perturb the disk or move either normal slice.

`source/CollarIsolationCore.lean:85` proves `Poincare4D.ActualOriginalCollarSheetIsolation.collarIsolationTarget_holds`. The local target is definitionally the unchanged `Poincare4D.ActualNativeDualClearingNext.originalCollarFirstSheetIsolationTarget` from spec commit `a296953ad1ae4730736d227b9ff7b654d7810b4b`. Target001 was compiled and frozen before proof. `CollarIsolationConsumer.lean` expands the entire original telescope; Audit001 checks both the Core and expanded consumer types against the original frozen Prop by Lean definitional equality.

## Exact result and preserved data

Inputs are the original native smooth four-manifold (with its explicit `IsManifold JFour ∞ X`), two actual normal-product diffeomorphisms, the selected normal parameters `a,b`, original `TubeArcData A`, the selected complete matched edges `E`, `OpenWholeCollar W`, filling `F`, protection data `N`, and the SAME `ProtectedGenericDisk B`. The original raw `RichBoundaryGeometry W`, whole-sphere identities for `f,g`, and `SphereSheetArcConclusion f g ... A.arcs.pair` are retained verbatim. No mixed-position, desired sheet-avoidance neighborhood, new normal parameter, boundaryless conversion, successful cleared disk, or successful geometric dual is added.

The output is an open `V : Set ℂ` containing **all** `planeCoordinates ⁻¹' frontier lens`, satisfying `V ⊆ planeCoordinates ⁻¹' interior B.K`, such that every `z ∈ V` whose real source lies in `interior lens` satisfies

```
B.beta z ∉ Set.range (normalSlice O T a).
```

Thus `B.beta`, `W`, both original arcs, and the selected first sphere are unchanged. The output shrinks the protected neighborhood; it does not assert isolation on all of the original `B.K`, nor absence of first-sheet hits in the remaining disk interior. Some original assumptions are stronger than this leaf needs: the final proof does not use the separate `RichBoundaryGeometry` tuple or the second sphere identity, since the actual open paste and the retained whole-sheet arc conclusion already supply the needed information. They remain explicit in the unchanged raw contract.

## Actual geometry proved

1. **Uniform nonlinear normal blend (`NormalBlendIsolation.lean:11`).** If `f 0 = 0`, `HasDerivAt f nu 0`, and `nu ≠ 0`, then in one neighborhood of zero, simultaneously for every `theta ∈ [0,1]`,
   `(1-theta) • f s + theta • (s • nu) = 0 ↔ s = 0`.
   The derivative gives a slope in the open ball centered at `nu` of radius `‖nu‖`; convexity keeps its mixture with `nu` in that ball, which excludes zero. This supplies a genuine uniform zero-set neighborhood, not a pointwise tangent claim.
2. **Actual tube coordinates (`NativeSheetIsolation.lean:20,32,58`).** The fixed sphere is exactly the `ambientNormal = a` fiber on the actual open tube. The middle ribbon equation gives `σ • normal(t) = 0`; the actual join equation is precisely the nonlinear blend above with the genuine smooth cutoff coefficient in `[0,1]`. The original nonlinear corner equation is `a + (C.chart.chart (B(s))).1`. Its real derivative and nonzero velocity come from the original smooth curve and actual corner rank supplier. Both original orientations of the endpoint curves are retained, including the reversed `1-t` curve at the second corner.
3. **Whole closed lower edge (`OriginalEdgeIsolation.lean`, `OriginalLowerIsolation.lean:66`).** The actual zero/middle/one OPEN paste identities cover the complete edge domain. Small end pieces use the genuine `W.zero` and `W.one` corner identities. The source homeomorphism inverses have second coordinate `y/sourceScale(x)` or `y/sourceScale(1-x)`, and the lower ribbon inverse has first coordinate `y/edgeScale(x)`; all denominators are proved positive. Consequently, near every original point `(t,0)`, for **every `0 ≤ t ≤ 1` including both vertices**, `W.collar.map z` lies on the first sphere iff `z.2 = 0`.
4. **Opposite upper edge and final whole frontier (`CollarIsolationCore.lean:46,62,85`).** The retained `SphereSheetArcConclusion` places the open upper arc on `g` and off `range f ∩ range g`. The exact selected-sphere identity turns membership in the original first sphere into membership in `range f`. Closedness of the actual sphere image and global continuity of the SAME `B.beta` give genuine avoidance neighborhoods. The two upper endpoints are the already handled lower vertices. `frontier_lens_edges` covers every frontier point, and `B.eq_open` transfers the actual lower collar equation on `interior B.K`.

The final open set is the pullback of `interior B.K ∩ interior good`, where `good` is the actual interior-avoidance set. The proof first establishes a genuine neighborhood of every frontier point inside `good`. Taking its interior performs the whole-boundary gluing directly; a finite subcover or a new quantitative uniform radius is unnecessary for this exact target. No compactness or finite-cover certificate is assumed. No compactness of `V` is claimed.

## Actual verification

Official Lean 4.35.0; bounded local wrapper with 240-second / 5-GiB RSS watchdog. No dependency rebuild or object-bank scan.

Accepted receipts:

- `CollarIsolationTarget-001` (frozen before proof).
- `NormalBlendIsolation-002` (4 style warnings).
- `NativeSheetIsolation-003` (2 style/unused-section warnings).
- `OriginalEdgeIsolation-003`, `OriginalLowerIsolation-001` (zero warnings).
- `CollarIsolationCore-002`, `CollarIsolationConsumer-002` (zero warnings).
- `AuditCollarIsolation-001` (zero warnings).

**ALL37 / 7 owned logical modules / 16 internal-generated declarations / 0 private declarations; standard three axioms only; no owned axiom, unsafe, partial, or implementedBy declaration.** The audit includes internal/private constants, not just the named final theorem. Accepted warning count is **6**, all retained honestly. Exact frozen raw Core and literal expanded consumer both passed.

All 7 failed attempts, source snapshots, logs, and receipts remain. They concern tactic/API elaboration, ambiguous aliases, an explicit subtype argument, or the missing namespace opening in the expanded consumer. Failed compilations may contain Lean's error-recovery `sorryAx` diagnostic; no accepted declaration has it, and no source introduces `sorry`, a new axiom, or unsafe proof code. The final successful sources were not changed after their matching successful receipts.

`VERIFICATION.json` binds every owned source, object, accepted receipt, and all attempts. `SOURCE_PINS.json` records only exact direct imports and selected semantic antecedents at their first `LEAN_PATH` resolution. The historical `CompactNormalReadingCore` supplier receipt binds its successful source but predates original object-hash recording; current selected object bytes are pinned without inventing a historical source/object binding. Other explicitly recorded limitations remain visible. This packet does not retroactively re-audit the entire supplier library.

## Remaining hard-chain obligations

The separate frozen `originalRelativeMixedPositionTarget` remains **OPEN**: it must produce a relatively perturbed, globally smooth disk that retains a whole germ of this same collar while achieving finite transverse mixed first-sheet hits and the required uniqueness away from disk double points. The present leaf supplies the genuine protected boundary exclusion needed to start that problem. It does not prove the old arbitrary `B` already has mixed transversality.

This packet does not manufacture StartData/ExitData for clearing, a geometric dual, boundaryless working-region data, a prescribed sign cancellation, an embedded disk, DET, an infinite Casson standardness statement, or the full Freedman theorem. Original human Freedman semantic certification is **NOT_REVIEWED**. This is the author's compiled proof packet, not an independent review.

Git: the preceding 24-file SPEC was committed as `a296953ad1ae4730736d227b9ff7b654d7810b4b` and the index released. The parent subsequently granted an exclusive 65-file scope-only index window. The proof is ready for that exact commit; consult the Git record for its SHA. No foreign source is modified.
