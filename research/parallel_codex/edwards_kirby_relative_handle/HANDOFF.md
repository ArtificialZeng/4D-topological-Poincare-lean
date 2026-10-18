# Actual attaching-side collar straightening, k=1, n=3

This batch implements the actual **initial collar step** in Edwards–Kirby Lemma 4.1. It does not claim the full deformation to identity on the entire handle. Both sources are frozen in `source-freeze.json`; old accepted sources and canonical/reference files were not changed.

## Exact source contract

Namespace: `EdwardsKirbyRelativeHandle`.

* `Spatial = Fin 3 → ℝ`, with its native sup norm.
* `Side = Icc (-1 : ℝ) 1`.
* `SpatialCube = closedBall (0 : Spatial) 4`, literally the closed three-cube for this norm.
* `HandleSource = Side × SpatialCube`, `HandleSpace = Side × Spatial`.
* `inclusion` is the literal inclusion retaining both coordinates.
* `Emb1` is the compact-open subtype of continuous maps `e : HandleSource → HandleSpace` that are injective, satisfy `|e(p).side|=1 ↔ |p.side|=1`, and equal inclusion on both attaching sides. Compact source and Hausdorff target give the explicitly proved `isClosedEmbedding_embedding e`. The proper-boundary condition is the one in E–K, not compact-preimage properness.
* `sourceBoundary = {p | |p.side|=1 ∨ ‖p.spatial‖=4}` is the full ambient product boundary, including the complete transverse cube boundary.

`exists_attaching_side_collar_deformation` constructs, with **no geometric existence certificate as input**, an actual open `P : Opens Emb1`, `hi : inclusionEmbedding ∈ P`, and `Ψ : C(P × unitInterval, Emb1)` such that:

1. `Ψ(e,0)=e`.
2. At time one it is exactly inclusion on the entire closed collar `1/2 ≤ |p.side|` and `‖p.spatial‖≤3`.
3. At every time it equals the original `e` on **all** `sourceBoundary`.
4. At the actual inclusion parameter it is inclusion at every time.

Because every output is in the actual `Emb1`, both attaching sides stay fixed and the whole proper-boundary preimage equality stays true for **every** time. This is not merely identity normalization at one parameter. Continuity is compact-open continuity of the whole deformation, obtained from a jointly continuous evaluation map and actual currying.

## Actual formula and proof

For all spatial points, including points outside the source cube, set

```
χ(z) = max 0 (min 1 (7 - 2‖z‖)),
w(t,z) = 1 - t χ(z)/2.
```

Thus `1/2≤w≤1`, `χ=1` on cube3, and `χ=0` outside cube3.5. Define

```
j_t(b,z) = (w(t,z)b,z).
```

On the variable inner band `|b|≤w(t,z)`, the output is

```
j_t(e(b/w(t,z),z));
```

outside it, the output is `(b,z)` itself. The implementation uses the actual `projIcc` globally to define the normalized source point; it proves that this is precisely `b/w` on the inner band. At its entire closed boundary, normalization hits an original attaching side. The original `e` is identity there, so the two output pieces coincide exactly. `Continuous.if_le` proves continuity across this seam for all embedding parameters and all times jointly.

Crucially, `j_t` after `e` uses `w(t,e(...).spatial)` — the **actual output spatial coordinate**. The proof does not require `e` to preserve `b`, any spatial coordinate, or product fibres. Global injection follows from injection of `j_t` and `e` on the inner part and from the disjoint inner-image/strict-outer regions. The entire proper-boundary equality is proved from the original boundary condition and the exact seam identity.

The actual open neighborhood `P=collarNeighborhood` is produced by requiring the original map's spatial error to be `<1/4` uniformly on the compact `HandleSource`. This is a native compact-open maps-to-open condition and contains inclusion with zero error. For a source point on the entire transverse boundary `‖z‖=4`, the same error bound gives `‖e(p).spatial‖>15/4`. Consequently both the input and output widths are exactly 1, so the collar conjugation equals the **old** `e` there. This separately establishes the full ambient boundary preservation; it is not inferred from preservation of the two attaching sides.

## Nonidentity, genuinely mixed-coordinate witness

`HandleCollarExample.lean` constructs `mixedSideEmbedding` by the actual Möbius formula

```
a(z) = max(-1,min(1,z₀))/8,
e(b,z) = ((b+a(z))/(1+a(z)b), z).
```

The denominator is proved positive everywhere on the side interval. The map is continuous and injective, maps a point to the two target attaching sides exactly when the source point is on them, and fixes both of them pointwise. It changes the side coordinate as a function of a spatial coordinate, so it is not a map with a preserved spatial `b` regarded as an external parameter. At `(b,z)=(0,(1,1,1))` its side coordinate is `1/8`, proving it is not inclusion. Its spatial error is exactly zero, so `mixedSideEmbedding_mem_collarNeighborhood` actually places it in the constructed `P`.

## Published construction and precise remaining producer

Primary input actually read: Edwards–Kirby, *Deformations of spaces of imbeddings*, printed pp.66–67 and 69–70, as saved in `open_smoothing_source/sources/edwards_kirby_1971_powell.pdf` and the pre-existing rendered pages. Printed p.67 displays the collar-conjugation piecewise construction from Proposition 3.2 and then its use to deform into embeddings fixed on `[1/2,1]B¹ × 3B³`. The source here gives an explicit variable-width linear-contraction implementation of that initial collar straightening. It proves the stated output directly; it is not presented as a transcription of every original auxiliary collar chart.

The full target from `next-global-consumer-review/REPORT.md` still requires the endpoint to be identity on **all** `[-1,1]×cube1`, including the central side region. This batch does not supply that endpoint. The next geometric input must actually produce the relative periodized torus homeomorphism / bounded lift for a general coordinate-mixing embedding after this collar step, fixed on the entire attaching-side cylinder. The existing absolute `OriginalLocalExtension` has no theorem saying it preserves arbitrary spatial fixed subsets, so it cannot silently substitute for that producer.

Printed p.69 supplies the subsequent compactification strategy: first obtain a bounded homeomorphism on `B¹×ℝ³` fixing the whole `∂B¹×ℝ³`, extend it by identity to `ℝ⁴`, and then use a **four-dimensional** radial expansion `γ`, identity on the central two-cube, before conjugating and extending at infinity. A merely transverse radial compactification of a bounded coordinate-mixing map is not justified: bounded side displacement need not approach zero at transverse infinity. The full side-fixing and identity-extension steps must be proved. No such bounded lift, relative torus family, final `Ψ`, or spatial support-locality certificate is assumed or declared as a theorem in this batch.

## Verification and role

`development/` contains the actual successful whole-source development logs. `evidence/verify.py` is the fresh author gate: empty new objects, no development-object fallback, both frozen sources compiled in dependency order, complete native constant enumeration including private/generated declarations, and only `propext`, `Classical.choice`, `Quot.sound` permitted. Runtime loader/source resolution and before/after source/cache/control hashes are recorded. Old Mathlib/package/toolchain caches are reused read-only, not freshly rebuilt. This is author verification; independent review is separate and is not claimed here.

The final count and terminal run are recorded in `PROGRESS.json` and `evidence/verification.json`. Stop after this immutable batch; do not attribute the remaining full relative-handle deformation to these lemmas.
