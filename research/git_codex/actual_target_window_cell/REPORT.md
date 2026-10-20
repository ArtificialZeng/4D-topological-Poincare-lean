# CX-ACTUAL-TARGET-WINDOW-CELL — author-verified geometry checkpoint

This packet proves the exact literal target deletion geometry needed for cell filling. It does not prove a 3-cell filling or the parent FullProductExists. The six mathematical modules are new; no frozen Codex or Claude source was edited.

The authoritative consumer is Poincare4D.ActualBoundaryPsi.TargetWindowCell.targetWindowCoord_iff_two_grooves in source/ActualTargetWindowArchBProfile.lean:183. Put r=1/32, A=2π+15/128 and B=2π−15/128. For x=(θ,q), define

RA(x)=sqrt((Re q)^2+max(128(θ−A),0)^2),
RB(x)=sqrt((Im q)^2+max(128(B−θ),0)^2).

The theorem proves, for either original sign s, that membership in the existing targetWindowCoord s is exactly

θ∈[2π−1/4,2π+1/4], ‖q‖≤8,
r²≤(RA(x)−1)²+(Im q)², and r²≤(RB(x)−1)²+(Re q)².

These are proved from the actual original target map and its Parameters, not defined from a proposed Φ. The 128 factor is exactly 4/wtε; the radius 1/32 is exactly 4*wtr*2. Both are verified through the existing original hook and arm formulas.

The proof obligations discharged here are:

- Literal signed quadrants cell s a b, four-cell cover, adjacent intersections equal the actual coordinate cut faces, diagonal intersection equals the actual q=0 slice. No standard-cell conclusion is inferred from this cover.
- An explicit homeomorphism floorDomain s a b ≃ₜ floorFace s a b. Its domain is a subset of the actual punctured torus torSurf; the forward map is exactly the original floorSurfHomeo inverse. This retains the lateral A band. A literal A-band apex belongs to every signed cell and has height 2π+513/4096, which is strictly above the flat floor; this certifies that replacing the full floor domain by pageQ would omit real points.
- The actual outer face has the explicitly marked product outerArc a b × I, with map (q,t)↦(thF'+t/2,q). Its floor and ceiling intersections are exactly the corresponding endpoint arcs and are disjoint.
- The hook profile iff its original strict hook parameter image, with actual inverse parameters σ=cA−φ/κH and ζ=64(ρ−1)+64*sgn(c)*Im(q)*i, followed by the existing untwistDisk to original Parameters.
- The complete A profile, with both original straight arms and the hook. The original-Parameters iff is actualArchADeleted_iff_profile; its only branch condition is the actual longitude interval sI≤σ≤sIII, not a geometric certificate. The straight-arm inverse parameters are explicit affine formulas.
- The analogous complete B profile, using the previously proved actual tubeChart_sym, with exact original target base and normal-circle coordinates.
- tube_core_window_cases internally recovers the A or B longitude interval for every actual tube point over the short window. It uses the original four tube pieces, sOf_cases, their angle bounds, and coe_eq_cases. No longitude classification is assumed.
- actualDeleted_iff_two_profiles eliminates all Parameters and longitude conditions. The displayed targetWindowCoord iff and cell_iff_two_grooves follow. In particular the two original Bool signs have the same literal coordinate exterior, although their original target parametrizations differ.

The parent gap remains precise: construct marked geometric homeomorphisms of the grooved quadrant cells (or another matching decomposition), prove compatibility on all shared faces, and paste the bijective product map with the prescribed full floor, ceiling involving rhoSurf, and fixed outer-linear marking. This packet does not prove that floorDomain is carried to the same quadrant by the prescribed ceiling marking, does not identify a cell boundary with a standard sphere, and does not construct a cell ball map or FullProductExists. No conclusion about actual global boundary psi, exchange, DET, global collars, or the original theorem is made.

A concrete next geometric route is to write each nonnegative-quadrant groove condition as y≥sqrt(max(r²−(RA−1)²,0)) (and its x analogue), flatten the groove in a small coordinate strip while fixing the outer cylinder, and verify preservation of the other groove on the overlap. This is a proposed construction, not a proved theorem in this packet. A generic ball or boundary extension certificate must not be added as a hypothesis to FullProductExists.

Validation: final official Lean 4.35 receipts are Cell-003, CellFaces-002, HookAProfile-005, ArchAProfile-005, DeletionBranches-001 and ArchBProfile-002. All six final mathematical logs are empty. The unique Audit-001 covers ALL 138 owned declarations: 81 named and 57 internal/generated, zero private; it rejects owned axioms, nonstandard transitive axioms, unsafe, partial and implementedBy. Only propext/Classical.choice/Quot.sound occur. Fourteen key #print axioms outputs are included. The audit source enumerates declarations by their actual defining module, not a hand-selected theorem list. All failed and superseded local records remain present.

Exact source/receipt/object/environment bindings are in source-manifest.json, successful-receipts.json and READY_FOR_COMMIT.json. dependency-source-bindings.json records only directly relevant read-only geometry/contract source hashes; no whole-library census was performed. No dependency was rebuilt. Source commit is null until root assigns an actual Git commit. Independent acceptance and parent completion are not claimed.
