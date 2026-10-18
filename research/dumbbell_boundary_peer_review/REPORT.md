# Independent review: actual dumbbell ambient boundary

**FINAL PASS**, 2026-10-17. Reviewer: `cell_stretching`; author of the two reviewed sources: root. No author source, canonical source, reference source, or configuration was edited. Prior standard-cylinder and co-core results are dependencies, not new independent-review output of this batch.

## Frozen sources and independent gate

| Source | Public declarations | SHA-256 |
|---|---:|---|
| `research/dumbbell_boundary/DumbbellBoundary.lean` | 9 | `6f58163b11126b5fe8505ab9c7873bff06c63cd5071ca7783b80e807d4105345` |
| `research/dumbbell_boundary/DumbbellBoundaryPieces.lean` | 4 | `f9a7d0bd96d64fe07e6361acc2c9246ee47ed3efdb3653147b49b922594d8976` |

The author FINAL PASS was read before starting this gate. Both complete sources were then compiled again by official Lean 4.35.0 into **this peer directory's own objects**. The first fresh object supplies the import of the second source. The author `objects/` directory is absent from `LEAN_PATH`.

- Both source checks: exit 0, empty diagnostics, zero warnings.
- All **13** public declarations: transitive `#print axioms` lists contain only `propext`, `Classical.choice`, and `Quot.sound`.
- Independent declaration scan agrees with the frozen author's list, including leading whitespace; the one private helper is correctly excluded from public queries and is checked as part of the complete source and transitive proof bodies. There are no unqueried named instances in these sources.
- **5728** actual import-header sources and **5766** total tracked hashes are unchanged before/after. The closure includes official package/configuration inputs and the reference invariance-of-domain source. No unresolved imports or forbidden proof tokens.
- Both final source hashes match the frozen manifest.

Authoritative machine result: `evidence/verification.json`. Exact commands and outputs are in that JSON and `evidence/{DumbbellBoundary,DumbbellBoundaryPieces,all-public-axioms}.log`; all queries are listed in `evidence/AxiomAudit.lean`. Reproduce from the workspace root:

```text
python3 research/dumbbell_boundary_peer_review/verify.py
```

## Complete mathematical review

Both reviewed sources were read in full. The actual consumed interfaces were also checked in canonical `DumbbellBall`, `CocoreStandardAttachment`, `CocoreCylinderCoordinates`, `CocoreBall`, and `CocoreBallNeighborhood`. The full invariance-of-domain comparison proof and its actual Brouwer-instance chain were independently read and built in the immediately preceding `research/invariance_domain_reuse` task; that separate report records the official 3405-job build and the concrete `S3` instance probe.

### Ambient interior and full frontier

The private foot comparison first uses the **whole ambient** `CocoreBallNeighborhood.ambientChart` restriction. Consequently the standard foot's interior criterion is in the original `S3`, not in a foot subspace.

`sphereBall_mem_interior_iff` applies the actual invariance-of-domain comparison twice, reversing the two embeddings for the converse. Both maps have the same genuine closed Euclidean three-ball source and the same original `S3` target. The use of `(𝓡 3)` is correct; its `BoundarylessManifold.isInteriorPoint` argument is proved by the actual boundaryless model. No ambient extension of the new ball or local-flatness hypothesis is introduced.

`sphereBall_image_openBall` passes from that pointwise equivalence to the full image equality. Its reverse implication explicitly uses `interior_subset` to recover a representative in `range sphereBall`; there is no surjectivity assertion onto all of `S3`.

`sphereBall_mem_frontier_iff` uses closedness of the actual embedded image, and then the actual source condition `dist x 0 ≤ 1`. Thus failure of the strict ball inequality is exactly membership in the unit sphere. `sphereBall_image_sphere` also uses closedness to exclude additional frontier points outside the image. These are ambient statements for the complete union.

`sphereBoundary` is the restriction of the **same** `sphereBall` to its complete source `S2`. Its closed embedding follows from continuity, compactness of `S2`, and injectivity inherited from the original ball embedding. `range_sphereBoundary` is proved from the preceding whole-image equality. `boundaryHomeomorph` is therefore onto the actual ambient frontier, and its apply formula retains the exact inherited ball parameterization. No sphere/frontier identification is supplied as an input field.

### Complete original tube and both original feet

`longCylinderBall_mem_sphere_iff` expands the proved product coordinates. Long height `s ∈ [0,3]` is transported to co-core height `2s−3`; its two endpoint faces are therefore exactly `s=0` or `s=3`. Normal coordinates scale by the actual positive factor `normalRadius/δ`, so normal-boundary membership is exactly `‖w‖=δ`. The proof uses and proves all required positivity facts; it does not substitute a product norm ball for the Euclidean ball.

For the entire original joining tube, its actual long-cylinder height is `1+t ∈ [1,2]`. Hence neither free long-cylinder end cap occurs. `sphereTube_mem_frontier_iff` correctly reduces to the transverse boundary circle, **including original times `t=0` and `t=1`**. `sphereTube_mem_interior_iff` uses the actual closed transverse disk bound to identify the complementary strict inequality. In particular, both attaching disks' transverse interiors are ambient interior points of the union, and their transverse edge circles remain frontier.

For either complete foot, `sphereCocore_mem_frontier_iff` uses the actual marked normalization, whose whole attaching disk is `(1,w)` with unchanged `w`. The left foot has long height `s`; the right has `3−s`. Their only free end face is normalized `s=0`; normalized `s=1` is an attaching face and contributes frontier only at the normal boundary. Both Boolean cases are actually proved. The criterion is explicitly stated in the established normalized coordinates; it does not silently claim that the arbitrary disk-straightening homeomorphism preserves the old physical co-core height.

## Scope

This batch proves the actual joined ball's ambient interior/frontier and a full `S2` parameterization, plus exact predicates on the whole original tube and feet. It assumes no exterior collar and proves no such collar. The original boundary can now be identified precisely when constructing seam charts, but these results alone do not establish local flatness, an ambient ball-pair chart, a Brown/Schoenflies application to the exterior, the parent Kirby comparison, or the complete 4D theorem. No correction is requested.
