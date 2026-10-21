# CX-TARGET-WINDOW-GROOVE-FLATTENING — marked single-quadrant checkpoint

This packet constructs a genuine homeomorphism from the SAME literal positive target quadrant to an explicitly defined quarter cylinder. It proves the exact images of the complete original floor, ceiling and coordinate-cut markings. It does not construct FullProductExists or a compatible four-cell assembly.

The main map is TargetWindowGrooveFlattening.flattenBoth (s) : TargetWindowCell.cell s false false ≃ₜ quarterCylinder (ActualTwoGrooveFlattening.lean:116). The source is the original literal target cell from be8526eb4cfcf6e7b163dad562530419a6c54d9d. The target is defined independently by the original real window, norm≤8 and nonnegative real/imaginary coordinates. Neither source nor target is defined as a desired map range. No ball, spherical-boundary or desired boundary-extension certificate is an input.

Write z=(θ,x+iy), r=1/32 and a=1/4. The actual A clearance is

gA(z)=sqrt(max(r²−(RA(z)−1)²,0)).

The packet proves continuity, 0≤gA≤r<a, and on y≥0 the exact closed equivalence AOutside(z) iff y≥gA(z). The ambient A map keeps θ and x and replaces y by

F_g(y)=y−g/(a−g)·max(a−y,0).

Its explicit global inverse replaces y by

I_g(y)=y+g/a·max(a−y,0).

Both compositions and joint continuity are proved. In particular this is a real ambient homeomorphism, not a bijection with an assumed inverse. The restricted flattenA is a homeomorphism from the same original cell to the literal remaining-B quadrant. It preserves θ and x and fixes the D8 outer circle pointwise.

The support separation is exact. Low y by itself does NOT exclude the B hook. The proved lemma bOutside_of_a_changed_low requires gA>0 and 0≤y≤a. If x≥a, x² gives strict BOutside. If 0≤x<a, positive clearance forces θ>2π+θA, hence the B max-height is zero; y≤a then gives strict BOutside. When y≥a or gA=0 the map is the identity. This proves preservation of the same B inequality and of the D8 bound, including all closed boundaries. No claim of disjoint θ supports is made: the actual separation uses transverse clearance and the coordinate strips.

The B map is the conjugate of the A map by the explicit involution J(θ,x+iy)=(4π−θ,y+ix). This gives a second true ambient homeomorphism and its actual restriction from the remaining-B quadrant to quarterCylinder. Their composition preserves θ and fixes the original outer cylinder pointwise. No generic Schoenflies/Alexander extension is invoked.

The original closed band is retained exactly. ActualWholeFloorRibbon proves bandPt c '' Bpar iff aRim on the original window, where aRim is (RA−1)²+y²=r². The reverse direction constructs actual σ and ζ with ‖ζ‖=2, including both straight arms and the hook polar inverse; it is not inferred from the already-proved strict-interior result. Consequently the whole original floor, not just floorPage, is exactly its flat floor page together with this rim. The analogous original ceiling is proved using the true windowR and its inverse; the coface and normal-circle gauges remain the original ones.

The public complete face laws are in ActualMarkedQuadrantFlattening.lean:

- flattenBoth_full_floor_iff (line 200): original floorSurf membership iff fullFloorLabel of the image. That label is θ=thF' OR the explicitly defined A ribbon y=0 and (RA−1)²≤r².
- flattenBoth_full_ceiling_iff (line 213): original windowR '' floorSurf membership iff fullCeilingLabel of the image. That label is θ=2π+1/4 OR the B ribbon x=0 and (RB−1)²≤r².
- flattenBoth_old_imag_cut_iff (line 225): original y=0 iff the separate oldACutLabel at the image, namely y=0 and r²≤(RA−1)².
- flattenBoth_old_real_cut_iff (line 233): original x=0 iff the separate oldBCutLabel at the image, namely x=0 and r²≤(RB−1)².

These are both directions. The A push fixes the original B rim pointwise; the B push fixes the whole new A ribbon and the flat bottom pointwise. The old A cut label is proved invariant under the B map. Thus the original cut points are not silently identified with the new ribbons. The two components of each old cut are still specified by these explicit inequalities; identifying their individual torus edge parametrizations remains part of the later boundary-map construction.

The corrected marking issue is essential. The A-band apex has non-floor θ and is sent to y=0 with θ unchanged. Therefore the old assertion that the whole floor becomes the planar bottom would be false. This packet instead proves the bottom-disk-plus-ribbon label. It also does NOT glue the four unmarked quarter cylinders along their entire coordinate planes: doing so would wrongly identify distinct original band points. The labelled cut subregions, rather than the full planes, are the actual gluing data.

Remaining parent work is substantive: obtain the explicit actual punctured-torus quarter domain and edge parametrizations; construct a complete compatible boundary homeomorphism from these bottom/top disks plus ribbons and split cut faces to the prescribed product-cell boundary; extend it by a genuinely applicable ball/radial extension after supplying that boundary map; and prove shared-face compatibility before pasting four cells. The prescribed ceiling involving rhoSurf and the exact original outer-linear law must survive this construction. This packet supplies no desired boundary homeomorphism as a hypothesis and does not claim FullProductExists, a global boundary psi, smoothing/rounding, exchange, DET, a global collar, or completion of the original theorem. The maps here are TOP homeomorphisms; no C-infinity claim is made.

Validation is bounded and actual. Final official Lean 4.35 receipts are GrooveLinePush-002, ActualAGroovePush-002, ActualAQuadrantFlattening-002, ActualGrooveFaceLaws-002, ActualTwoGrooveFlattening-001, ActualWholeFloorRibbon-002 and ActualMarkedQuadrantFlattening-003. All seven final mathematical logs are empty. The ONE Audit-001 checks ALL 188 owned declarations (133 named, 55 internal/generated, zero private), with only propext/Classical.choice/Quot.sound, and rejects owned axioms, nonstandard transitive axioms, unsafe, partial and implementedBy. Eighteen key #print axioms outputs are retained. The audit enumerates by actual defining module, not a selected public theorem list. All failed and superseded logs/receipts remain.

The seven new source modules, audit, all records, environment, source/receipt/object hashes and exact host list are frozen. No dependency was rebuilt and no old source, Git, Engine or UI was changed. Source commit is null pending root's actual commit. This is an author-verified checkpoint; independent integration acceptance is separate.
