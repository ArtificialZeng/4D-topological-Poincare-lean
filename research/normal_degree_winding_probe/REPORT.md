# Normal degree versus native winding: interface audit

Read-only source investigation plus a small executable normalization probe, 2026-10-16. No frozen source, canonical module, or configuration was modified. **The general ball-degree/winding comparison is not yet proved.**

## Executable result

`NormalizationProbe.lean` imports the already canonical `CircleGeneratorIndex` and `PuncturedNormalWinding` with the two reference local-degree endpoints. Its two proved probes are:

1. `native_winding_standardCircleLoop`: Mathlib's `AddCircle.windingNumber` of the actual path `t ↦ (t : ℝ/ℤ)` is `+1`. The proof identifies that entire path with `AddCircle.zsmulLoop 1 0 1` and uses its explicit real lift.
2. `nativeWinding_eq_legacy`: for **every** `a : FundamentalGroup loopCircle 0`, native winding equals `(fundamentalGroupUnitAddCircleEquivInt a).toAdd`. The proof first calibrates both homomorphisms on that same actual positive path, then writes `a` as its integer power using the existing equivalence and its proved generator value. It does not choose an arbitrary abstract isomorphism of cyclic groups.

The positive complex parametrization is fixed by the already proved Mathlib formulas `AddCircle.homeomorphCircle_apply` and `AddCircle.toCircle_apply_mk`: for period one, that path maps to `Circle.exp (2 * π * t)`. The probe's second theorem has basepoint **zero**. It is not silently a theorem for arbitrary target phase or a homological degree theorem.

Official 4.35 probe: PASS, no warnings, both axiom queries contain only `Classical.choice`, `Quot.sound`, and `propext`. SHA of `NormalizationProbe.lean`: `377292ec61fc153cce121175abf4fcf3b57e63126ac356764a959ffffc7758b7`. All 5,305 actual import-header source hashes plus 35 configuration/checker records are unchanged; forbidden-token and unresolved-import scans are empty. Reproduce with `python3 research/normal_degree_winding_probe/check.py`; see `evidence/verification.json` and `evidence/check.log`. This is a source/interface probe against the checked dependency environment, not an independent fresh rebuild of the whole closure.

## Exact general target, including arbitrary phase

For `r > 0`, a continuous complex field on the closed radius-`r` disk, and nonzero boundary values, define its actual boundary-angle map `ρ : C(loopCircle, loopCircle)` by

`ρ θ = phaseCoordinate.symm (FramingInvariant.phase (f (r • (phaseCoordinate θ : ℂ))) ...)`.

Here `phaseCoordinate` is the existing period-one `AddCircle`/complex-circle homeomorphism, and the omitted argument is the actual proved boundary nonvanishing. The desired boundary winding is the native winding of `standardCircleLoop.map ρ.continuous`. Its basepoint is `ρ 0`, **not assumed to be zero**. This definition needs no positive-real value of `f r` and no bound on the boundary's norm; phase normalization always lands in the unit circle. If `f` is bounded by the actual normal-disk radius, its punctured-disk boundary path has this same integer definitionally through `FramingInvariant.normalAngle` and `normalWinding`.

The most useful final interface is therefore:

`euclideanBallDegree (d := 1) hr (actual repr-transported f) hb = boundaryWinding r f hb`.

After that, `normalIndex  r f = boundaryWinding r f hb` under the existing finite-regular-zero conditions is immediate from `normalIndex_eq_euclidean_localDegrees` and `euclideanBallDegree_eq_finsum_localDegrees`. It requires no new index-invariance assumption.

## Remaining proofs, and existing inputs

**1. Ball degree to normalized boundary sphere degree.** There is no general exported endpoint of this shape in the inspected reference `LocalDegree` sources. `BoundarySphereDegree.euclideanLocalDegree_eq_boundarySphereDegree` only handles an isolating unit ball centered at one zero, with boundary already mapped to the unit sphere; it does not cover a general disk map with many zeros. The direct general proof can use the already compiled/public `Homology.relativeReducedConnectingIso_naturality` (`Relative/ReducedMap.lean:50`) and `closedBallBoundaryHomologyIso` (`Local/ClosedBall.lean:49`), together with the actual radial homotopy equivalence of the punctured target plane. The source fundamental class is *defined* by this boundary isomorphism (`Local/ClosedBall.lean:112`). The underlying `closedBallBoundaryHomeomorph` is private, so a new public comparison must unfold the public isomorphism and establish the concrete normalized-boundary map formula; no field can assume the desired scalar equality.

**2. Sphere self-map degree to native winding.** `FundamentalGroup/CircleDegree.lean` and `CirclePowerDegree.lean:56` prove the old integer action of actual circle power maps, not equality with `euclideanSphereDegree` or the degree of an arbitrary circle map. Their broad reference objects were absent from the configured stable build directory at inspection; no build of those modules was performed in this audit. The canonical `CircleGeneratorIndex` supplies the needed positive-generator calibration without importing them, as the probe demonstrates.

A viable homological route is `hurewiczOne_surjective` (`Homology/HurewiczOne.lean:116`), its actual naturality `hurewiczOne_map` (`PiecewiseLinear/FirstHomologyCarrying.lean:92`), and `reducedSingularHomologySuccIso_naturality` (`Homology/Reduced/Comparison.lean:72`). They would identify the scalar action on reduced `H₁` with the calibrated integer action on `π₁`. These are source-located candidates, **not all independently compiled by this probe**. In particular `FirstHomologyCarrying` also imports PL vocabulary; avoid pulling in a large unrelated closure merely for its short naturality proof. Because source and target are the same circle, a common change of sign of the homology generator cancels in the self-map action. One need not assume an arbitrarily chosen homology generator is the positive complex loop; one must prove the actual loop's action and the natural comparison.

An alternative uses a continuous lift of a circle map to `ℝ`, its integer period, and `LoopSpace.freeLoop_comp_homotopic_circlePow` to reduce to powers. This still needs lift/period construction for every continuous map and a homological sphere-degree computation of every integer power; the existing theorem asks for those lift data and is not a ready classification endpoint.

**3. Arbitrary boundary basepoint.** Before using a based-at-zero action theorem, normalize `ρ` by subtracting `ρ 0`, and prove native winding is unchanged by this translation. `IsCoveringMap.exists_path_lifts`, `liftPath_lifts`, and `AddCircle.windingNumber_eq_div` are already present in Mathlib and express the proof directly: add/subtract a fixed real lift at both endpoints, preserving their difference. This is a small missing transport lemma, not an assumption that the original boundary value is a positive real scalar. The degree side's corresponding constant complex rotation has determinant `+1` and hence degree `+1` by the compiled `LocalDegree.LinearDegree` theorem.

These three bridges are the precise next development. The probe resolves only the explicit positive-generator/native-versus-legacy normalization at basepoint zero. None of this identifies a preferred longitude of the actual immersed core, or proves an arbitrary ambient relative-intersection invariant; that geometric comparison remains separate.
