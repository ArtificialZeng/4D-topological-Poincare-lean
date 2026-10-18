# Next global product: bounded read-only interface assessment

## What is actually available

The new frozen `every_disk_point_flat` supplies a finite-dimensional ambient plane/half-plane chart at every point of the SAME compact old disk, with the whole-disk membership equation. Compactness can select finitely many such sources. Neither finite selection nor those injective individual charts proves that different normal leaves agree or avoid each other. Its disjunct also does not yet assert the precise intrinsic D2 boundary trace required by some general collar interfaces.

Relevant checked producer/consumer contracts:

- `research/connelly_collaring/CompactCollaring.lean:14` defines `HasLocalCollar B U` by an ACTUAL map `h : C(closure U × I,X)`, zero-face identity, injectivity, full preimage of B exactly t=0, and openness of the complete initial-strip image in X. `exists_compact_collar` at line 77, for compact Hausdorff X and compact B, constructs a global closed collar from this local data. It is a substantive producer but cannot be applied directly with X=S3, B=the free-boundary disk: a one-sided strip including its zero face is not open in S3. It would require an actually constructed cut/one-sided space and correct edge charts first. No such space has been built here.
- Reference `Topology/BicollaredComplement.lean:14–26` defines `IsBicollared S` equivalently by an OPEN embedding `S×ℝ→X` fixed at zero. `Topology/BicollarNeighborhood.lean:34` derives it from an existing closed interval product embedding whose whole image is a neighborhood of S. These are consumers of a genuine product, not a producer from the current OPH chart cover.
- Reference `Topology/PiecewiseLinear/SpanningDiskPrism.lean:156` has `IsCombinatorialManifold.exists_centered_prism_neighborhood_of_spanning_disk`; `SpanningDiskBallNeighborhood.lean:18` supplies a PL-ball neighborhood of a proper disk. Their exact inputs include an actual finite combinatorial 3-manifold and `IsPLHomeomorphOn` for the entire disk, not merely continuous local flat charts. Current charts do not provide those PL certificates.
- Reference `Topology/ThreeManifold/TorusCut/Taming.lean:76`, `hasPLPieceAtlas_of_bicollar`, starts with an ACTUAL torus bicollar and a PL atlas. Using it to obtain that very bicollar would be circular.
- `Topology/Schoenflies/BrownSchoenflies.lean:182`, `exists_side_disks_of_height_collar`, requires an actual global height function and whole collared sphere band homeomorphism. It does not manufacture that collar from our chart cover. `Embedding/ProductChartCollar.lean:9` likewise requires a supplied product chart.

This is a check of these concrete APIs and the bounded searches around collaring/taming/spanning-disk modules, not a claim that the entire reference repository has no other theorem. No extra library was compiled and no new conjectural Lean interface was created.

## A genuine boundary obstruction

A product `closed D2 × [-ε,ε]` can be embedded in S3. Its image CANNOT be an ambient neighborhood of the ENTIRE zero disk: a point `(z,0)` with z on the D2 boundary is a boundary point of that 3D source. Such a point cannot map to an ambient interior point under an embedding of manifolds with boundary into boundaryless S3. Consequently neither `TwoSidedCollar`'s OPEN embedding `D2×ℝ→S3` nor a `range(product) ∈ nhdsSet(range disk)` condition is a legitimate direct goal for the unextended disk. This is an obstruction to that interface, not to the existence of a normal thickening.

The appropriate ambient-neighborhood goal must extend the disk BASE past its original boundary, using the actual outer half-plane chart, or first construct a genuine cut-space collar and then fold it back with the correct edge behavior.

## Concrete first construction: extend the disk past its old boundary

There is a short genuinely applicable negative-annulus construction, using already proved whole-torus APIs rather than a new tame-disk premise. Fix λ=1/8 and define, for the old radius-three circle z and 0≤t≤1,

```text
A(z,t) = finiteOuter sign (z, −λ*t*r₀*surfacePhase(sign0,z)).
```

Its normal norm is λ*t*r₀≤r₀, so the original CLOSED normal disk supplies every parameter. `Round7FiniteOuterDiskRead.isEmbedding_finiteOuter` gives injection of the full torus. In an equality between two A points it first recovers z and then the real factor t (r₀>0 and phase≠0). Thus A is a genuine compact embedded annulus.

`finiteOuter_mem_disk_iff` at `round7/FiniteOuterDiskRead.lean:37` says membership in the ENTIRE old disk is a NONNEGATIVE radial multiple s*r₀*phase with s∈[0,1]. Equality with −λ*t*r₀*phase forces −λ*t=s, hence t=s=0. The annulus therefore meets the old disk exactly along its old zero-normal outer boundary. The old pointwise `finiteSpanningDisk_originalOuterCircle` together with `finiteOuter_original_mark` identifies this seam with the SAME original boundary parameter (radius-eight source rescaled to radius-three outer mark); old disk injection then supplies ALL cross fibers, not only the seam inclusion.

Compact pasting gives an explicit larger disk: on |d|≤1 use the old D(d); on 1≤|d|≤1+λ/4 use A(3*d/|d|, 4*(|d|−1)/λ). The normal factor is precisely −4*r₀*(|d|−1), matching the existing positive old annulus's formula. The source is the literal closed complex disk of radius 1+1/32. Continuity at |d|=1 follows from the exact seam formula; injection has inner/inner, outer/outer and the just-proved cross-fiber cases. The old D2 is contained in the INTERIOR of this larger base disk.

A7's actual outer box has |u|,|v|<r₀/4 and whole old disk iff v=0 and u≥0. All of the new negative annulus lies within −r₀/8≤u≤0, so even its new outer edge is STRICTLY within that ambient box. Whole torus injection gives the annulus equation v=0 and −r₀/8≤u≤0 in the chart; its union with the old disk is locally v=0, u≥−r₀/8. At the old seam it is a plane; at the NEW outer edge it is a translated half-plane. Root's original-boundary half-plane signature is sufficient for this construction once these whole-image equations are explicitly proved. The source edge must not be placed at u=−r₀/4, where the existing open box would exclude it.

This is a verified mathematical construction plan with exact injection/disjointness inputs, NOT a newly compiled theorem. It removes the unextended-base obstruction but still does not construct the coherent GLOBAL transverse product. Its short actual gluing proof would be a useful next producer; it must not itself be renamed a bicollar. The stronger full-torus product below includes an additional relative-mark obligation.

## One concrete producer to attack, with the full retained torus

For sign fixed, let D be the OLD `finiteSpanningDisk sign`, T be A7's `finiteOuter sign`, and r₀ be the ORIGINAL `GlobalSelfPlumbing.normalRadius` (not the small attaching radius). Let θ denote a unit phase and z=3θ the corresponding old outer-circle parameter. The old disk's outer annulus has intrinsic disk parameter

```text
D((1−t/4) θ) = T(z, t*r₀*surfacePhase(z)),  0≤t≤1.
```

This coefficient is read from the existing `planePieces` outer formula `(4−t)/3 • z`, followed by the old `rescaleFour`. It is not a newly chosen disk parametrization; exposing this simple readout would be an appropriate helper if needed.

A useful single actual producer is an OPEN ambient embedding `N : O → S3`, where O is an actual open subset of `ℂ×ℝ` containing the entire old closed unit disk at zero and the compact full torus model below, with

```text
N(d,0)=D(d)                     for every old closed-disk d,
N((1−Re(w)/(4*r₀))*θ, Im(w))
  = T(z, w*surfacePhase(z))     for EVERY ‖w‖≤r₀, every θ.
```

The stated torus model lies over radial base coordinates [3/4,5/4], so the base MUST extend beyond radius one. The OPEN domain must contain that whole compact model; merely a small normal interval near the center circle does not control the full original closed solid torus. A closed product restriction can then be extracted by compactness. This is a precise proposed proof target, NOT a theorem or supplied hypothesis. It is intentionally not recorded as a Lean axiom/structure field.

The full model zero intersection reproduces the known old radial annulus (Re(w)≥0, Im(w)=0), so the desired formulas are consistent on their known overlap. `surfacePhase` retains the actual signed winding; replacing it by a constant would silently change the relative framing. A final pure integer corrected-mark equation still requires the actual phase-versus-rotation comparison and any supported ambient correction, not only a homology degree.

## Shortest viable construction choices and risks

The explicit route is to reconcile the A6 cap-product normal parameter (imaginary coordinate in the original generator tube) with the A7/port phase normal parameters on their FULL overlaps, then construct a common signed transverse field/flow or a topological relative patching construction. Those parameters are NOT currently proved equal on overlap. The source charts are only continuous OPHs, so averaging their ambient normal directions or invoking a smooth flow is unjustified. Compactness can give a uniform small radius only AFTER the piece maps agree on overlaps and one has actual local injectivity for the resulting single map.

The generic topological route would need a real locally-flat-with-boundary → extended-base product neighborhood theorem, with normal-side consistency and the prescribed outer strip retained. Connelly applies once the actual cut/side local collars exist, but that missing cut-and-edge construction cannot be renamed the available local flatness theorem.

Even a small unmarked product would settle a meaningful next node but would NOT by itself prove the full closed T formula above. To use a small product, one additionally needs an explicit ambient shrinking/extension of the ENTIRE original retained torus into that neighborhood and a proof transporting every closed normal-disk parameter back. The existing attaching-tube radius change fixes the retained outer mark; it is not such an outer-torus shrinking theorem.

No counterexample to the actual normal-product/pair goal has been found. The proved obstruction is only the invalid unextended-D2 open-collar interface. The remaining task is an actual global relative producer, not another pointwise chart wrapper.
