# Whiskered Whitney nullhomotopy — author-compiled packet

Task `CX-CODEX3-WHISKERED-WHITNEY-NULLHOMOTOPY`, Codex CLI3. User-provided context: integration `a7c0fd742`, predecessor host commit `5b7a5637c`. No Git was invoked. All writes are inside this new scope; no model dispatch, push, foreign-author writes or coordination-file edits occurred.

Both authorized checkpoints are complete at author level. No circle/disk adapter remains OPEN in this packet. Independent review and integration acceptance are not claimed.

## Actual label definition and first checkpoint

`SheetWhiskers f g` contains only a basepoint b, source anchors u₀/v₀ and actual whisker paths α:b→f(u₀), β:b→g(v₀). There is no equality, nullhomotopy, disk or success field.

At an original common image point `h : f u = g v`, with actual source paths p:u₀→u and q:v₀→v, `whiskeredIntersectionLabel W h p q` is an element of **`FundamentalGroup V W.base`**. It is the class of the chronological path

```text
(α.trans (p.map f.continuous)).trans
  (((β.trans (q.map g.continuous)).cast rfl h).symm)
```

Thus the label is constructed from α, f(p), inverse g(q), inverse β, with endpoint transport along the actual common-point equality. It is defined at one intersection independently of a Whitney arc or a second intersection. `whiskered_label_source_choice` proves independence of source-path choices when the **source** spaces are simply connected. Whiskers themselves remain fixed data.

`mapped_source_paths_homotopic_of_labels` proves the genuine groupoid comparison. Source simple connectivity gives α·f(pₓ)·f(c) ≃ α·f(pᵧ) and the corresponding right-sheet relation. Equality of the two separately defined labels then cancels the approach paths in the actual path-homotopy groupoid and gives `f(c) ≃ g(d)` relative to the original endpoints. This produces both the literal two-sheet loop nullhomotopy and its conjugate by α·f(pₓ).

The generic raw target has arbitrary source spaces X,Y with `[SimplyConnectedSpace X]` and `[SimplyConnectedSpace Y]`. There is **no** `[SimplyConnectedSpace V]` premise. Its first official checkpoint passed **ALL38**, including generated declarations, before the sphere/circle checkpoint continued.

## Genuine sphere arcs and original circle filling

`sheetRangeHomeomorph f hf` is the homeomorphism from the original compact injective source onto the **entire original range** of f in the Hausdorff V. `liftSheetArc` uses its inverse on every point of the actual arc. The endpoint proofs construct `liftSheetPath`; `liftSheetPath_map` proves the whole mapped path equals the original arc pointwise. An unrelated source path is never assumed to equal that arc.

The source is the unchanged predecessor `CleanSphereArcs.SphereTwo`, definitionally the same metric unit sphere as the existing proved `DifferentialGeometry.Topology.sphereTwoSimplyConnectedSpace`. This actual source lemma is discharged, not left as an assumption.

`actual_clean_arcs_homotopic_of_labels` lifts both original clean arcs, invokes the generic comparison and explicitly casts the endpoints back to `A.left 0` and `A.left 1`. It proves the homotopy of the **literal** `cleanLeftPath A` and `cleanRightPath A`, hence nullhomotopy of `cleanWhitneyLoop A` and its specified actual whiskered conjugate.

`circleMap_nullhomotopic_of_loop_null` supplies the missing original-circle adapter. A nullhomotopy of the literal two-arc loop first compares the two arcs relative to their endpoints. `circleHomotopyToRight` uses that homotopy on the upper semicircle of the unchanged predecessor `circleMap A` and keeps the actual right arc on the lower semicircle. Stationary endpoints give the gluing equations at both real-axis points. The final circle map factors through the actual interval via `circleTime`, and the interval is contractible. The unchanged `Poincare.Topology.exists_disk_extension_of_nullhomotopic` then supplies a continuous map on the original complex closed unit disk with the **exact original boundary values**.

`sphereWhiskeredWhitneyTarget_holds` assembles the entire chain. Its geometric/group premise is only equality of the two actual labels, together with the actual compact injective sphere maps, clean arcs on their ranges, preimages, whiskers and source paths. No ambient SC, desired loop-nullhomotopy, circle-nullhomotopy or disk is an input. Its output includes the actual loop and conjugate nullhomotopies, nullhomotopy and closed embedding of the original circle map, and its continuous disk filling.

`actual_component_whiskered_whitney_filling` specializes to the literal existing `LevelComponent U g c v₀`. The group is the based fundamental group of that **same original working component**, and the circle and disk take values there. This removes `ActualWorkingComponentSC` from this filling result by replacing it with the actual same-label hypothesis; it does not prove that the component itself is simply connected. No Boundaryless assumption on W is introduced.

## Exact receipts

Official Lean **4.35.0 Release**, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, ran through [environment/build.py](environment/build.py), with a 240-second timeout and 8,000,000-heartbeat bound per module. Builds were sequential and dependencies reused read-only.

The final gate is **ALL75** over ten mathematical modules, including **23 internal/generated declarations** and zero private declarations. It scans ownership by module and rejects nonstandard transitive axioms, unsafe/partial declarations, `implementedBy` and owned axioms. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Current source | Final receipt |
| --- | --- |
| WhiskeredLabelTarget | [001](build/WhiskeredLabelTarget-001.json) |
| WhiskeredGroupoidComparison | [002](build/WhiskeredGroupoidComparison-002.json) |
| SimplyConnectedSourceComparison | [003](build/SimplyConnectedSourceComparison-003.json) |
| RawWhiskeredCheckpoint | [001](build/RawWhiskeredCheckpoint-001.json) |
| AuditWhiskeredCheckpoint | [001](build/AuditWhiskeredCheckpoint-001.json) |
| SphereArcLift | [002](build/SphereArcLift-002.json) |
| WhiskeredSphereTarget | [002](build/WhiskeredSphereTarget-002.json) |
| WhiskeredSphereNullhomotopy | [002](build/WhiskeredSphereNullhomotopy-002.json) |
| WhitneyCircleLoopAdapter | [002](build/WhitneyCircleLoopAdapter-002.json) |
| WhiskeredWhitneyConsumer | [002](build/WhiskeredWhitneyConsumer-002.json) |
| RawWhiskeredWhitneyConsumer | [002](build/RawWhiskeredWhitneyConsumer-002.json) |
| AuditWhiskeredWhitney | [002](build/AuditWhiskeredWhitney-002.json) |

All twelve final sources have matching source/snapshot/log/environment/object hashes and zero warnings. All **six failed attempts** remain with their immutable logs and source snapshots, including the premature missing-import attempt. [verification.json](verification.json) indexes every final receipt and preserved failure. The verifier checks **126 predecessor packet files** against its existing manifest with no mismatches. It does not rebuild or modify the predecessor.

Reproduce receipt verification from the worktree root with `python3 research/git_codex/whiskered_whitney_nullhomotopy/environment/verify_packet.py`. Exact API/provenance references are in [SOURCE_LEDGER.md](SOURCE_LEDGER.md); dependency source/object hashes are in [DEPENDENCIES.json](DEPENDENCIES.json).

## Residual inputs and mathematical boundary

The actual on-W injective sheet placement, original clean arcs, basepoint/whiskers and original source preimages/paths remain raw geometry. Earlier clean-arc/transversality producers can supply the arcs when their separate hypotheses hold. The current result still requires equality of the **two actual labels**.

For DS204, an indexed family can use `G := FundamentalGroup V W.base` and the actual function `i ↦ whiskeredIntersectionLabel W (h i) (p i) (q i)`. This packet does not duplicate DS097/DS204 finite arithmetic or prove a pairing involution. Correct identification of these labels and signs with the original geometric group-ring intersection data, and actual vanishing of that group-ring sum, are **not supplied**. Mathlib's vertex-group multiplication reverses chronological path composition (`FundamentalGroup.mul_def`); no unproved external convention/sign identification is asserted.

The filling disk is continuous and may be singular. Immersion, the prescribed Whitney framing, Whitney moves/DET, geometric cancellation and the final same-W product remain unproved here. Root end-neighbourhood/open-end-pair producers and prior bottom/top/modification producers were not duplicated. The original Poincaré goal remains open.
