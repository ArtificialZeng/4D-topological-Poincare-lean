# Independent review: actual parent co-core and cut-open quotient

**FINAL PASS**, 2026-10-17 (Asia/Shanghai). No mathematical defect or requested final repair was found. No author proof, canonical source, frozen reference, or configuration was edited.

## Frozen review objects

| Source | Public declarations | SHA-256 |
| --- | ---: | --- |
| `ParentCocore.lean` | 21 | `4d353d9921662eca3254605e6d268e3ab2418d2fda08422baf83f958feff9495` |
| `GeneratorCocore.lean` | 24 | `40d57140e4f18e7600eee6e15132e23e556a02f05bbb4f9ac799ff0ebda5fbb1` |
| `CutParent.lean` | 37 | `f0bef55a68da05979262020a36998b688b85831c21d810240d9037ed0f0e0038` |

All paths above are under `research/actual_parent_kirby_bridge/`. The entire final three sources were reread after their final source locks, including the private representative and relation proofs used for quotient descent. The preliminary record is explicitly pre-freeze and not a PASS certificate. The final read record and independent gate use only the listed final hashes.

The canonical source APIs are dependencies, not new proof objects certified by this review. In particular some earlier explicit-tube sources were authored by this reviewer and independently checked previously. They are not relabelled as new independent work here. The fresh gate compiles all three new sources into this peer directory's own objects, using the canonical base only; it never uses author-batch objects. The audit imports both sibling branches `GeneratorCocore` and `CutParent`.

## Complete semantic checks

### Actual co-core product and its saturated position

`Cocore` is the explicit compact product `Icc (-3) 3 × closedBall 0 normalRadius`. It maps through the actual outside inclusion by `(y,w) ↦ (i*y,w)`. Norm and real/imaginary coordinate calculations prove every parameter lies in the real outside base, uniformly at distance at least one from both port centres. Coordinate recovery proves injectivity, hence the actual product has a closed embedded image in the parent quotient.

`range_cocoreOutside` proves the entire outside range equals the slice with base real part zero, preserving the complete normal-disk coordinate. The old attaching ports have strictly nonzero real base coordinate. The full original adjunction collision criterion therefore excludes every local-piece representative from the cut image. `preimage_cutSet` is the complete saturated quotient preimage, not just one inclusion or a centre-slice statement.

The ambient literal-boundary equivalence retains both product end caps and the side: the co-core image is on that boundary iff `y = -3`, `y = 3`, or `‖w‖ = normalRadius`. No separation statement about the whole parent is made. The source proves an embedded closed three-dimensional product; it does not identify the cut-open parent with a ball.

### Whole generator tube and orientation readings

For every allowed outside-arc time, the factor multiplying `1 - 2*t` in the actual real coordinate is strictly positive. The proof uses the actual `portRadius`, nonnegative hump and `sin ≤ 1`; it is not a centre-only approximation. Thus `Re(gamma(t,u)) = 0` iff `t = 1/2`, including the whole transverse family.

The local arc cannot meet the cut by the proved full quotient trace exclusion. The positive periodic circle's outside arc uses the reversed affine time `2 - 2*theta`. The AddCircle interval representative argument explicitly treats the identified endpoints, giving the unique global circle time `3/4`. These facts apply to every transverse parameter, and the explicit tube's literal Re/Im family formula transfers them to the entire closed solid torus.

The full `tubeCutDisk` coordinates are calculated as

```text
y      = (7/16)*cos(Re(w)/2) - Re(w)/4,
normal = normalRadius * exp(i*(pi/2 + Im(w))).
```

Its continuity and closed embedding are derived from the genuine whole tube and its injection, not supplied as inputs. The exact tube/cut-set intersection equality is proved in both directions and retains all disk parameters. This two-dimensional disk lies on the `‖normal‖ = normalRadius` side of the co-core boundary; it is not claimed to lie in its three-dimensional interior.

The actual derivative readings are checked in their stated parameters: transverse height derivative `-1/4`, outside-arc real derivative `-3` at `t = 1/2`, and **positive periodic-circle** real derivative `+6` at `theta = 3/4`. The last proof uses the actual time reversal's derivative `-2`. It does not assign a desired crossing sign by convention or confuse the two longitudinal parameters.

### Genuine split quotient and full folding fibres

`CutOutside` is the actual disjoint sum of the two closed half-outside bundles, one with nonnegative and one with nonpositive real base coordinate. The original whole local patch is attached to these halves by the actual old port maps with their recovered side labels. Port injectivity/continuity and closed half-space geometry are proved. Compactness, Hausdorff separation and the two branch closed embeddings follow from the actual adjunction theorems. The reference `AdjunctionSeparation` proof was also read: its hypotheses are compact trace, Hausdorff source branches and the proved continuous injective attaching maps; it has no ball or framing premise.

The folding map is a real `Quot.lift`. Its private coherence proof uses the actual port identification, and continuity uses the quotient topology and the continuous sum representative. Every original quotient representative has a preimage, so the fold is surjective and a quotient map. Two closed embedded, disjoint copies of the whole co-core product are constructed in the cut quotient and fold pointwise to the original product.

`preimage_fold_cutSet` treats all actual cut-quotient representatives and proves its full preimage is exactly the union of these two copies. `fold_eq_iff` additionally proves every folding fibre, including the old attaching seams. For a local/outside collision, the original collision theorem first supplies an actual port. Its strictly nonzero real base coordinate and the two side inequalities force the correct cut-half label; only then does new cut-port coherence identify the points already in the cut quotient. The proof does not assume `forgetHalf` is globally injective. For outside/outside collisions it is injective away from real part zero; at zero, the exact outside-slice description recovers the same complete `(y,w)` parameter, with equal half labels giving the same cut point and different labels giving the two co-core copies. Local/local collisions use the actual old local embedding. This exhausts the actual quotient representatives, so no extra seam fibres are omitted.

## Independent official gate

Command: `python3 research/actual_parent_kirby_bridge_peer_review/verify.py`.

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 Apple Darwin. All three complete-source runs exited zero with empty diagnostics. The separate audit queried all **82** distinct public declarations, including the named compactness and Hausdorff instances, using a whitespace-tolerant parser. All axiom sets are contained in `{propext, Classical.choice, Quot.sound}`. Forbidden-token and unresolved-import scans are empty.

The actual recursive import-header closure contains **4,989** source files. All **5,029** tracked source/configuration/freeze/checker/read-record hashes remain fixed before/after, and the three final source locks match. Machine evidence is `evidence/verification.json`, with exact commands/environment, complete source and axiom logs, public declaration list, independent object hashes and the before/after ledgers.

## Exact scope

This is the actual **one-kink prototype**, for both signs. It constructs and locates the full embedded co-core product, proves its exact whole-tube intersection and actual parameter derivatives, and constructs the cut-open quotient with its continuous quotient fold and exact doubled-co-core fibres. It does **not** prove that the cut space is a four-ball, identify an independent standard dotted-slice-complement or Kirby model, give a finite-kink Kirby comparison, identify a parent Kirby zero or preferred framing, or prove ambient/framing isotopy, Casson-handle standardness, or the original four-dimensional recognition endpoint. Radial roof collars, an actual cut-space-to-ball map, and the subsequent complete parameter/gauge comparison remain separate geometric obligations.
