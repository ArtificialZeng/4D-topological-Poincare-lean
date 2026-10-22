# Actual zero framing: missing smooth prescribed-class producer

Status: exact raw target frozen in source/SmoothPrescribedGermTarget.lean and actually elaborated by official Lean 4.35.0 (exit 0, standard three axioms, two unused-binder style warnings). This is NOT a proof of the target. No existing mathematical source, task state, model or UI changed. Existing actual input is the original `RelativeTwistGeometry G` on SAME B′; C1 owns producing G, C2 owns the new whole collar, root owns Euler, and C4's completed ratio proof is retained.

## What is already proved, and what is not

| Interface | Code evidence | Scope |
| --- | --- | --- |
| Actual integer zero ↔ continuous nonzero extension of EXACT prescribed quotient section | `ActualIntegerFramingObstruction.actual_extension_iff_integer_zero`, ActualIntegerFraming.lean:76–79 | PASS. `HasNonzeroExtension` is only continuous, on the original closed source S, with exact boundary values. |
| Raw original immersion on compact contractible S → smooth FREE native quotient frame | `ActualSmoothNormalFrameApproximation.actualSmoothNormalFrameTarget` / proven Final | PASS. No prescribed boundary agreement. |
| Already smooth prescribed native u, nonzero quotient on S → a second smooth column, retaining u | `ActualSmoothNormalTrivialization.actualPrescribedNormalCompletionTarget_holds`, PrescribedNormalCompletion.lean:136ff | PASS. Does not produce u from zero integer. |
| Free smooth frame → actual immersed H with complete native zero jet and a uniform product room | `ActualImmersedNormalThickening.actualImmersedNormalThickeningTarget_holds` | PASS. H has full native rank; no global embedding or fixed physical boundary tube. |
| Exact current literal sigma → smooth native u with equality everywhere on boundary | Not supplied, and unsupported in this generality | The current sigma can be only piecewise smooth. |
| Same prescribed nonzero CLASS → smooth native boundary-germ representative with relative nonzero homotopy | Missing genuine next producer | Proposed exact task below. |
| Zero class → smooth full-disk first column in that same class → first-column-preserving H | Missing consumers | Existing approximation/completion/H machinery is sufficient for a concrete route, not already theorems of these exact signatures. |
| Full pointwise physical attaching-tube matching | Missing | Neither class homotopy nor native zero-jet equality alone gives all fixed-radius parameter equations. |

## A real obstruction to a tempting target

The ACTUAL representative is built with

`cornerCutoff ρ t := min 1 (max 0 (4*t/ρ-1))`

at BoundaryCutoff.lean:102, then `zeroBlendCurve`, `oneBlendCurve`, clipped time, and continuous `edgeCurve` pasting at BoundaryEdgeCurves.lean:104–185. Unless specific endpoint derivatives happen to cancel, the clamp has slope jumps at ρ/4 and ρ/2. The exported WholeBoundarySection deliberately promises native and quotient CONTINUITY only. Thus exact pointwise smooth extension of arbitrary such sigma is not implied. This is a specification limitation, not a defect in the proved integer obstruction or an obstruction to the mathematical Whitney framing class.

No arbitrary topological disk comparison e or `circleFrontier e he` may be treated as a smooth boundary parametrization. Work on the actual complex lens / actual physical Plane frontier.

## Recommended next C4 contract: smooth representative of the ACTUAL prescribed class

Use the original ambient telescope, B, B′, theta, room, τ/ε/sign/U/V, `G : RelativeTwistGeometry ...`, e/he and an actual `D′ : ActualIntegerFramingData B′.beta B′.smooth complexLens (sameSourceDiskHomeo e) (insertedSigma G e he)`. D′ is the already-proved normal-coordinate/integer data; it is NOT a desired smooth representative input. This target does not need integer zero yet and therefore can run independently of the Euler closure.

Let `ρ := endpointRoom E`; p:Frontier has literal Plane coordinate p.val and physical time `p.val.1`. Define the CLOSED geometric anchor subset of Frontier by

```
anchor p :=
  p.val.1 ≤ ρ/8 ∨ 1-ρ/8 ≤ p.val.1 ∨
  (ρ ≤ p.val.1 ∧ p.val.1 ≤ 1-ρ)
```

These are both original corner segments and both FULL prescribed middle segments. They leave only the two genuine transition bands on each edge available for smoothing. Do not replace the anchors by a single basepoint or remove the middle prescription.

Output the following exact objects, without taking any of them as input:

1. An actual open `Ω : Set ℂ` containing every `frontierBase p`.
2. `u : ∀ z : ℂ, TangentSpace JFour (B′.beta z)` with native total-section `ContMDiffOn IPlane JFour.tangent ∞` on Ω, and `mk (u z) ≠ 0` in the LITERAL `DiskNormalQuotient B′.beta z` for every z∈Ω.
3. A family `H : ∀ t : unitInterval, ∀ p : Frontier, DiskNormalQuotient B′.beta (frontierBase p)`, with JOINT continuity of `(t,p) ↦ ⟨frontierBase p,H t p⟩ : NormalTotal B′.beta complexLens`, every value nonzero, and

```
H 0 p = Submodule.Quotient.mk (transportedPrescribedLift B B′ theta p)
H 1 p = Submodule.Quotient.mk (u (frontierBase p))
anchor p → ∀ t, H t p = Submodule.Quotient.mk (transportedPrescribedLift B B′ theta p)
```

In particular the new smooth representative retains the ORIGINAL prescribed middle and corner classes pointwise, and the whole framing class is connected to the old actual sigma by a genuine nonzero homotopy. It is not selected from an arbitrary free frame and declared canonical. The quotient equality, rather than equality of arbitrary tangent lifts, is the correct invariant at this step.

An original consumer must instantiate this with `insertedSigma G e he` and the SAME B′, and transport the explicit Frontier homotopy through the continuous existing circleFrontier only for the winding/nullhomotopy conclusion. It must never assume that circleFrontier is smooth.

## Executable proof leaves, with no new success premise

**R1 — real smooth anchor germs.** Use D′.coordinates to read the genuine quotient in smooth global coordinates on the actual open regular room. Establish that the ACTUAL coefficient of the prescribed section has a smooth ambient source germ at every anchor point.

* In the two corner anchors, the old clamp is identically zero, so the literal field is the ORIGINAL `actualNormalVector ... 1` on its real two-dimensional corner patch. The original patch is smooth; actual inverse native chart derivatives provide smoothness of its columns. C1's G.outside_germ and fitting's strict middle support keep the new disk equal to the old map on a real open germ there. Both incident edge germs come from the SAME two-variable corner vector; equality merely at the corner is insufficient.
* In each middle anchor, the literal field is `middleNative E theta.sign side t`. Use the actual `CanonicalSphereArcNormal.canonicalNativeNormal_smooth` (theorem already in the closure), the original smooth tube derivative, and the smooth original upper normal field. Differentiate/project in the actual native tangent/quotient bundles; do not replace X by an unqualified R4 model. The source retractions onto each physical edge use the original first coordinate t, with upper edge `(t,t*(1-t))`. Extend the smooth COEFFICIENT function off the edge in a narrow real source strip. A coefficient extension uses the frame at the new source point, so it does not mistakenly identify tangent fibers of different ambient points.
* The corner anchors and middle anchors have positive gaps (ρ>0); endpoint sources have genuine two-dimensional corner charts. A finite smooth partition can paste the actual local coefficient germs while keeping their exact anchor values. This is the nontrivial native geometry producer; it is not an assumed `SmoothOnBoundary` certificate.

**R2 — relative smoothing without changing the framing class.** The actual prescribed coefficient on compact Frontier is continuous and nonzero. Choose a uniform positive margin below its minimum norm. Extend this continuous coefficient to the ambient source (ordinary closed-set vector-valued extension; zero away from the boundary is allowed). Use the proven `ActualRelativeNormalCoordinates.smooth_relative_approximation` (RelativeSmoothApproximation.lean:36–79), with the closed anchor set and the ACTUALLY PRODUCED open smooth anchor germ from R1. The result stays uniformly close on Frontier and agrees exactly on the anchor set.

Convert the smoothed coefficient back with D′.coordinates.frame, giving a genuinely smooth native section near the complete physical frontier. Nonzero on the frontier follows from the uniform margin; openness/compactness yields an open collar room Ω where it remains nonzero. In the actual quotient fibers set H(t,p) to linear interpolation between old and new classes. The same margin proves it never hits zero. Exact equality on anchors makes the homotopy stationary there. This uses only the supplied TRUE sigma nonzero field, not a second arbitrary endpoint sign choice or an unproved all-blend positivity condition.

This route deliberately avoids redoing the two-sign orientation task and avoids claiming every interpolation between two unrelated nonzero vectors stays nonzero. Uniform closeness is essential.

## Immediate zero-class consumer after R1/R2

A subsequent, distinct producer can now use the genuine old zero integer plus the produced H to show the NEW smooth boundary representative has zero integer. Existing `actual_extension_iff_integer_zero` yields a continuous nonzero extension of that representative over the SAME closed lens. Relative smooth approximation in actual coordinates, preserving the now-produced smooth boundary germ exactly, gives a smooth native first column nonzero on the entire disk and equal to the NEW representative all along the boundary. Compactness supplies a positive lower norm bound; shrink the actual open room if necessary. This is the missing upgrade from continuous extension to smooth framed immersion, not a restatement of the obstruction equivalence.

Then reuse `actualPrescribedNormalCompletionTarget_holds` to obtain a second column retaining the first. The existing thickening construction already has genuinely frame-dependent primitives: `constructed_normal_family_smooth`, `weighted_master_normal_first_jet`, `native_product_jet_equiv`, `uniform_native_full_rank_room`. Its public final target selects a free frame internally, so exporting a prescribed-frame version requires a real assembly that feeds the newly produced columns into these primitives instead of calling the free existential final theorem and discarding the prescribed column.

This yields an immersed thickening in the correct prescribed boundary FRAMING CLASS. Matching a particular old physical boundary tube at every parameter and a fixed positive radius remains separate: require an actual relative tube/isotopy comparison, compact embedded collar control, and exact markings. Do not infer this from a derivative jet, a setwise image, or class homotopy. No embedded disk, Whitney move, DET, Casson standardness or full Poincare follows yet.

## Ownership / delivery recommendation

C4 can independently own R1/R2 and their literal G/Frontier consumer in NEW `actual_smooth_prescribed_boundary_germ`. Freeze the exact native target before Core and prove the actual geometric anchor germs, not just a scalar cutoff lemma. Existing G remains an explicit already-assigned input until C1 seals it. C2's newly constructed whole collar is useful semantic support but is not needed as a hidden prerequisite for R1/R2; G already supplies the actual disk, quotient topology, frontier base, literal old field, boundary equality and original outside germs. Root Euler and orientation helper remain disjoint.

The accompanying raw Lean source is now frozen and compiler-checked, but its mathematical producer remains OPEN. The author must preserve the frozen telescope unchanged. Only direct suppliers were inspected; no dependency-bank audit, rebuild or worker dispatch occurred. Any separately authorized documentation commit does not prove the target.
