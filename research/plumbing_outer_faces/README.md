# Actual retained outer single-face charts

Frozen standalone source: `OuterFaceCharts.lean`, SHA-256 `fa6c333cefafb0db7470a5568a5923316c9c8003d2945b3168133d4b61760dea`.

This module constructs the two requested single-face chart families in the actual compact quotient `GlobalSelfPlumbing.Space negative`, for both signs. It imports the frozen `RadialDeficitWindow` research module, without editing any of the three corner sources or the frozen main formalization.

All chart parameters are actual coordinates. The common model is

```
FaceHalfSpace4 = {d : ℝ | 0≤d} × (ℝ × (ℝ × ℝ)).
```

The three remaining coordinates consist of one actual short phase angle and the real and imaginary parts of one actual complex Cartesian coordinate. `Complex.equivRealProdCLM` and its actual inverse supply the latter identification. The parameter domains are proved open in this concrete closed half-space, and the actual chart maps are proved open embeddings into the **whole** quotient. Their homeomorphisms onto their open ranges are constructed from those proofs; no chart, inverse, range openness, or coverage conclusion is an input.

## A. Outer base face, including zero normal

`BaseFaceSource` is `(Ico 0 1 × AngleWindow) × ball 0 normalRadius`. Its actual map into the outside piece is

```
base   = (3−deficit) • phaseWindow c angle
normal = the given Cartesian open-disk point.
```

The normal coordinate is unrestricted within the genuine open disk, including its center zero. No polar normalization is applied to this coordinate. The base norm is greater than 2, so both inner holes and all inner attaching ports are avoided. The range in the outside piece is exactly the product of the proved ambient base radial sector with the strict normal disk. This is relatively open.

Terminal interfaces in `Poincare4D.PlumbingOuterFaces`:

- `baseFaceDomain`, `isOpen_baseFaceDomain`;
- `baseFaceChart negative c`, `isOpenEmbedding_baseFaceChart`;
- `baseFaceHomeomorph`, `isOpen_range_baseFaceChart`;
- `exists_baseFaceChart_at` for every actual radius-3 base point and every actual normal open-disk point;
- `covers_outer_base_face` for every `p : Outside` with `norm(base)=3` and `norm(normal)<normalRadius`.

Both coverage theorems produce an actual chart parameter mapping to the supplied quotient point, with half-space height exactly zero. The latter theorem states coverage directly for actual outside-piece points rather than only for a coordinate model.

## B. Outer normal face, including the radius-two line

`baseAnnulus` is the actual Cartesian open set

```
{z : ℂ | 3/2 < norm(z) ∧ norm(z) < 3}.
```

In particular norm(base)=2 is strictly inside this base parameter domain. `NormalFaceSource` is this annulus times `Ico 0 (normalRadius/2) × AngleWindow`. Its actual map fixes the Cartesian base point and sends the normal coordinates to

```
(normalRadius−deficit) • phaseWindow c angle.
```

The source is not restricted by the old corner chart's stronger condition norm(base)>2. The lower bound 3/2 suffices to miss both holes and all ports. Its actual outside range is exactly the Cartesian base annulus times the proved ambient normal radial sector, hence is relatively open.

Terminal interfaces:

- `normalFaceDomain`, `isOpen_normalFaceDomain`;
- `normalFaceChart negative c`, `isOpenEmbedding_normalFaceChart`;
- `normalFaceHomeomorph`, `isOpen_range_normalFaceChart`;
- `exists_normalFaceChart_at` for each actual base point with `2≤norm(base)<3` and actual radius-`normalRadius` normal point;
- `covers_outer_normal_face` directly for every corresponding `p : Outside`;
- `covers_outer_normal_face_radius_two`, explicitly covering the entire requested norm(base)=2 line.

These coverage statements also produce actual parameters of half-space height zero. The radius-two theorem derives its strict upper bound from the exact supplied radius; it does not postulate an overlap, a missing chart, or a collar at that line.

## Whole-quotient openness

`outsidePorts_base_norm_le` proves the actual base norm of every inner port is at most `5/4`. The first family has base norm greater than 2; the second has base norm greater than 3/2. Both actual port-avoidance statements are proved before invoking `GlobalPlumbingInteriorCharts.isOpen_outsideInclusion_image`. That existing theorem uses the full adjunction-quotient preimage, which has an empty local branch and the precise relatively open outside branch. Thus openness here is in the whole plumbing quotient, not merely in the range of the closed outside inclusion. Embedding is separately derived through the actual physical coordinates and the previously proved radial embedding.

## Verification and limits

Official Lean `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiled the actual standalone `.olean`: exit 0, empty diagnostics. All 45 public declarations passed axiom inspection with only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`. Eight source/dependency hashes stayed unchanged, and all three frozen corner hashes were checked against their expected frozen values. Commands, logs, all-public queries, exact hashes, and machine-readable results are in `evidence/`.

Run in the official package environment `stable435/formal`, with `research/plumbing_corner` and this directory added to `LEAN_PATH`; producing the standalone `.olean` requires the explicit `--root` recorded in `evidence/verification.json`.

Together with the separate corner and interior/side constructions, these families supply the previously missing outer single-face coordinates for a future whole-compact-space atlas assembly. This module itself does not assemble or register that complete atlas, recognize every finite attached stage as a manifold, prove the new attachment's edge charts, assert smooth compatibility, or settle the framing comparison. No main aggregate, original reference, rc3 source, or frozen corner source was changed.
