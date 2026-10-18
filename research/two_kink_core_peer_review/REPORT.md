# Independent peer review: actual two-kink core and exact fibers

The two new sources `TwoKinkCore.lean` and `TwoKinkCoreFibers.lean` were independently read without edits. Their author is independent of this reviewer. Some existing one-kink primitives in the canonical `GlobalPlumbingCore` dependency were historically authored by this reviewer and independently audited earlier; the present report audits their **new two-kink use**, not a newly independent authorship audit of those old primitives. The previously reviewed port/quotient objects are available in the independent peer overlay. No frozen source, canonical module or original `.olean` was changed.

## Semantic conclusion

No blocking mathematical error or hidden geometric input was found. The new endpoint is a genuine continuous map from the entire actual radius-three complex closed disk into the actual four-hole/two-local-patch quotient, with the prescribed outer-circle boundary and exactly two distinct two-point fibers. The five-piece cover and the quotient collision analysis are actual proofs; none are constructor fields.

## Entire disk and exact pasting

`SourceDisk` is the literal radius-three disk from the established core model. `outerPiece` is its actual preimage of the four-hole outside base. The four `holePiece a` are actual **closed** radius-1/4 disks about the four separated centers, restricted to `SourceDisk`. Each is closed, and the outside piece is closed because the outside base is compact in the Hausdorff complex plane.

`source_cases` uses the closed-disk membership already held by every source point. If it is not outside all four open holes, it lies in one open hole and hence in that closed hole. It therefore covers every point of the full radius-three disk, including the hole centers and all circle boundaries; no puncture or deleted center remains in the source. The index `Option Label` has exactly five elements, so `closedPiece_cover` and the finite locally-finite condition describe a true closed cover.

The closed holes for different labels are disjoint: a point in both would put the two centers at distance at most 1/2, whereas their proved separation is at least one. Thus there are no missing compatibility checks at intersections of different holes.

`outsideCore` is the actual quotient inclusion of `(base,normal=0)`. Each `holeCore` is the actual local inclusion of the prescribed signed local axis, with source coordinate `base−center`. Its right-axis parameterization uses the already proved actual signed port map, not an unsigned replacement. The component maps are continuous by their actual inclusions and coordinate maps.

On an outside/hole overlap, outside membership forbids distance less than the port radius, while closed-hole membership gives distance at most that radius. `outer_hole_radius` therefore proves equality. The corresponding translated point is on the actual port sphere. `outsideCore_eq_holeCore` then uses the exact whole-port coherence of the actual quotient, at normal zero, and restores the original base point by `center+(base−center)=base`. Both port sides, and either plumbing sign, are covered by the actual local-axis formulas. This is pointwise agreement on the **entire** overlap, not only at a selected point.

`coreDisk` is obtained by the actual finite closed-cover pasting theorem. Its on-piece formulas are the theorem's exact evaluation formulas. At every source outer-circle point the norm-three base lies in the outside piece, and `core_outerCircle` gives precisely the existing actual outer marking with normal zero. It does not merely prove homotopy of the boundary maps.

## Exact collisions, including every seam representative

All four `sourceCenter` values are actual source-disk points, are pairwise distinct by the existing center-separation inequality, and have ambient norm strictly less than three. Each lies in its own hole. The coordinate-zero equivalence is literal source equality with that corresponding center.

Within the outside piece, injectivity follows from the actual outside inclusion. Within one hole, injectivity follows from the actual local inclusion, injectivity of the selected local axis, and invertibility of translation of the source coordinate. Thus no same-piece fold is assumed away.

The important mixed case `outsideCore_eq_holeCore_imp` uses the **full actual adjunction cell/lower collision theorem**. A collision produces an actual port representative. The dependent local-patch equality first recovers the patch index k. The established `localAxis_eq_port` then recovers the port side and the actual source coordinate. The outside port's base formula restores the original source point. Consequently an outside/hole collision is only equality of the original source points; no extra fiber appears through a seam or through another port.

For two hole points, injectivity of the **entire dependent coproduct** local inclusion rules out collisions between different local patches, even after the outside gluing. Once the patch index is recovered, equal axis sides use injectivity, and opposite sides use `localAxis_cross_iff`: equality occurs exactly when both local coordinates are zero. Translating back gives the two centers of that same patch, never centers belonging to different patches.

The theorem `core_eq_iff` exhausts all four outside/hole cases and proves both implications of

```text
core(x)=core(y) iff x=y or
  x=sourceCenter(k,s) and y=sourceCenter(k,not s) for some k,s.
```

The centers of each prescribed pair really do have the same value. `injective_doublePoint` additionally proves that the values for the two different patch indices are distinct. Finally, `core_eq_doublePoint_iff` describes the **entire** fiber of each value, for every source point, as exactly the two prescribed centers. It does not merely exhibit two subsets contained in possibly larger fibers. The source-center injectivity makes each such pair consist of two distinct points. `injective_away_centers` is a valid consequence of the same global fiber classification.

## Scope

This proves an actual continuous disk core with exactly two double fibers and exact outer boundary in the genuine two-patch quotient. It does not yet prove a strong deformation retraction onto that image, a rank-two free fundamental group, two independent boundary generator tubes, an immersion/normal-crossing atlas for the whole quotient, a manifold structure on the new two-kink space, preferred zero framing, ambient insertion into the original puncture, or Casson-handle standardness. Those are separate geometric/topological obligations. The result nevertheless removes the earlier missing disk-map/fiber input for this concrete multi-kink primitive; it is not a parallel-copy-of-one-generator construction.

## Reproducible independent gate

Run from the workspace root:

```text
python3 research/two_kink_core_peer_review/verify.py
```

`freeze-input.json` records both final author hashes. Both complete original files are checked with official stable Lean 4.35.0, writing fresh objects only under this peer directory. The second imports the freshly checked first object; its port/quotient dependency can use the earlier independently checked peer objects. The query input independently enumerates all 40 public declarations (25+15), including the terminal full fiber statements.

Exact commands, environment, raw complete-source diagnostics, query results, names, forbidden-token checks, dependency resolution and source-hash snapshots are retained here. The independently resolved actual import closure and both relevant author's frozen dependency snapshots are rehashed before and after. No whole-project rebuild is claimed as part of this review.

Final independent gate: **PASS**. Both complete source files had empty diagnostics under official Lean 4.35.0. All **40** public queries returned only the three standard axioms. All **10,425** tracked source hashes were unchanged and matched the frozen source/dependency snapshots; no unresolved imports or forbidden proof tokens occurred.

Frozen sources:

- `research/two_kink_core/TwoKinkCore.lean`: `688706c11ccfce92c15152531f40d294eb934bdb840a03a9094bdfab480740ea`
- `research/two_kink_core/TwoKinkCoreFibers.lean`: `3d445ec40448fa78ea2b3fcdd421e3292069c98271de6461bdbc0b851d4b3902`
