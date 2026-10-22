# Original incoming rounded compression sphere — full raw target PROVED

## Result and unchanged input

`Poincare4D.ActualIncomingJointCollar.actualRoundedCompressionSphereTarget_holds` proves the **byte-identical** frozen `actualRoundedCompressionSphereTarget` from b7237f36b9a3164cb3a6dfdf24b48ee5cfa29332. Its input is only the ORIGINAL `T`, `NoTerminalVertices T`, `v : Vertex T 1`, original `j`, generator `β`, and `0<δ<π`. The old cap, source profiles, chart containment, joint smoothness and ALL native rank statements are outputs, not successful premises supplied by the caller.

The constructed sphere is on the original `CellBoundary 3`, in the SAME literal `ieSet T v`, using exactly the existing `ieFamily` atlas and `ieMarkedChart T v hT j`. The source sphere has the existing canonical sphere atlas transported along equality of the TRUE norm-sphere sets. The target retains `JFour` and the physical halfspace model; no Boundaryless assumption is introduced.

`original_rounded_compression_expanded_raw_consumer` expands the full original quantifier body verbatim, rather than using a shortened target alias. `TARGET_FREEZE.json` records equality of the target source bytes and the target receipt accepted BEFORE any producer. The old copied target's comment saying “UNPROVED in this packet” is retained solely to preserve the required bytes; this successor's Main, raw consumer and verification record the now-PROVED status. No mathematical target or definition was changed.

## Actual global sphere formula

Let D be the genuine joint native collar family from b7237f36:

    D(t,z) = c(z, β exp(i t ρ(z))) on the original annulus,
             d(z) elsewhere,
    ρ(z) = oldBump(ε/8, ‖z‖).

This packet constructs actual global smooth real profiles θ and ell and defines ONE global formula

    σ(p) = D( θ(sh(p)), ell(sh(p)) · sxy(p) ).

There is no C0 seam map masquerading as a smooth immersion, and no assumed smoothing of σ.

The complete output includes global native C∞ and injective native derivative at EVERY source point, including both seam heights and both poles. The source/cap points and chart parameters are the literal old ones.

## Real profile producer

`ActualRoundedCompressionProfiles.compressionProfilesTarget_holds` is a substantive proved scalar geometry supplier. For every ε>0 with ε<1/4 and every 0<δ<π it internally chooses 0<a<b<1/2 and the explicit profiles

    θ(h) = δ + (2π−2δ) smoothTransition((h+b)/(2b)),
    χ(h) = smoothTransition((h+b)/(b−a))
           · (1−smoothTransition((h−a)/(b−a))),
    ell(h) = (1−χ(h)) · 2/√3 + χ(h) · (sqrt(1−h²))⁻¹.

It proves:

- θ and ell are globally C∞; ell is everywhere positive.
- θ=δ below −b, θ=2π−δ above b, and θ′>0 on |h|<b.
- θ(−a)<2δ and θ(a)>2π−2δ, retaining the central torus angular interval.
- ell=2/√3 on |h|≥b and ell=(sqrt(1−h²))⁻¹ on |h|≤a.
- For ALL |h|≤b, `|ell(h) sqrt(1−h²)−1|<ε/4`.

The parameters a,b are really selected from continuity neighborhoods at the old seam radius and from the clock endpoints. The scalar margin is derived using a convex blend of the true original cap radius and the unit radial coordinate. It is not assumed as a successful target-containment certificate.

The square-root singularities at h=±1 are not differentiated through a zero coefficient formally. `radialProfile_smooth` instead proves the REAL constant germ of ell outside its closed support, while applying the square-root/inverse calculus only where the radicand is strictly positive.

## Native derivative proof and the two seams

`CompressionSourceCoordinates` constructs an explicit REAL-linear continuous equivalence E3≃ℂ×ℝ whose formula is exactly `(x0+i x1,x2)`. Its composition with the unchanged sphere inclusion yields the actual `sphereCoordinates=(sxy,sh)`, with global native smoothness and injective derivative.

`CompressionMiddleGraph` proves the actual 3D→4D coordinate graph

    (z,h) ↦ (ell(h) z, β exp(i θ(h)))

has injective real derivative whenever ell(h)≠0 and θ′(h)≠0. Its second coordinate kills the height component of a kernel vector; then the unchanged first complex coordinate kills its horizontal component. `CompressionMiddleRank` composes this with the true sphere inclusion and SAME native chart, with actual source membership derived from the ε/4 margin. It uses genuine native derivative equivalences and tangent-space casts.

For |sh|≥b the cap coordinate is exactly `(2/√3)sxy`. The entire cap image lies in `closedDisk ∪ compactSourceCollar(ε/4)`, where the existing D has rank for EVERY time. `CompressionMarkings.capCoord_in_rank_region` derives that inclusion from the real radial margin at b and monotonicity of the source sphere radius.

The seam endpoints ±b do not have an open constant phase germ. `CompressionProfileJets` proves θ′=ell′=0 there using the true one-sided constant restrictions and `UniqueDiffWithinAt` on Iic/Ici. `CompressionCapChain` computes the actual first jet and identifies it with the fixed-time D composed with the original cap coordinate. Thus both seams are covered by a real derivative proof, not continuity of point values alone.

The independent native source lemma is C2's `ActualCompressionHemisphereRank.original_capCoord_derivative_injective`, proof SHA **3bd748fb8f66b2b84318c88077bc2b564a774721**. It proves the unchanged cap coordinate has injective derivative whenever the original height is nonzero, including the poles. This is a source-sphere theorem, not a successful cap or sphere input. `RoundedCompressionMain` actually discharges the intermediate source lemma and proves the full raw target without that premise.

## Exact markings

The lower and upper cap equations hold on their COMPLETE closed height regions, using D at δ and 2π−δ and the old `CompressionSphere.capCoord`, respectively. The central region |sh|≤a is exactly the SAME original marked chart at `(cylDir(p), β exp(i θ(sh(p))))`. All source normals, child index and β are retained. No replacement chart, disk or ambient space is silently substituted.

## Honest scope

This is a smooth **immersed** compression sphere. The two cap interiors may intersect or coincide; no global injectivity or embedded sphere is asserted. It is not a geometric dual sphere, an algebraic intersection ledger, framed Whitney disk, DET, Casson standardness, handle cancellation, or the full Poincaré theorem. It does not prove the same maps land in the old smaller saSet. All actual maps remain in the explicit incoming ieSet.

The generic old C0 compression is used only for its original source coordinate definitions; its conclusion is not promoted to smoothness. The whole new smooth sphere is proved from the actual joint collar and real profiles.

## Verification and reproduction

The actual official-4.35 Main and exact raw consumer each pass `#print axioms` with only `propext`, `Classical.choice`, `Quot.sound`. The complete module-origin gate includes all private/generated owned declarations and rejects owned axioms, unsafe, partial and implementedBy. `VERIFICATION.json` records its real count, warnings and receipt. Every failed compiler attempt and source snapshot is retained.

Each module uses `environment/build.py MODULE`; it enforces a live 240s / 5GiB watchdog and writes source/object/environment-bound receipts. No supplier rebuild, model launch, foreign source mutation or public push occurred. `SOURCE_PINS.json` binds only directly named suppliers and exact first-resolved objects; it is not a duplicate whole-bank audit.
