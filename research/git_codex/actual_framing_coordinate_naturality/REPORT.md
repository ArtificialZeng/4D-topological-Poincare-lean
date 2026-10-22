# Same-section signed framing-coordinate naturality — full raw targets proved

Both targets froze and compiled in FramingNaturalityTarget-001 before proof implementation. They retain the EXISTING `ActualIntegerFramingObstruction.integerWinding`. The independently prescribed sigma stays IDENTICAL throughout. This is distinct from the earlier coordinate twist, which changes sigma.

## Arbitrary real-linear complex-loop theorem

`Poincare4D.ActualFramingCoordinateNaturality.linearWindingNaturalityTarget_holds` proves, for every real continuous-linear equivalence A:ℂ≃L[ℝ]ℂ and every original nonzero continuous complex loop c:

    integerWinding (linearLoop A c) = orientationSign A * integerWinding c

`orientationSign` is exactly `if 0 < LinearMap.det (A:ℂ→ₗ[ℝ]ℂ) then 1 else -1`. `real_det_ne_zero` proves the determinant is nonzero for the actual equivalence; no singular-map convention is being used to hide a case. `real_det_formula` proves this abstract real determinant is the literal 2×2 determinant in the oriented real basis (1,I).

The proof constructs its deformation internally. Put a=A(1), b=A(I), v=b/a. `real_linear_normal_form` proves A(z)=a*(Re(z)+v*Im(z)). The actual imaginary part is det(A)/normSq(a), with a nonzero and normSq(a)>0, so v.im is nonzero and its sign is the real determinant's sign. `deformingColumn` linearly interpolates v to I or −I according to that sign. Its imaginary part stays strictly positive or strictly negative for EVERY t∈[0,1]. `skew_plane_ne_zero` proves the associated real map has no nonzero kernel. Thus the actual loop never crosses zero during `realLinearLoopHomotopy`; no GL deformation-retract theorem or desired successful homotopy is an input.

The endpoint is a*c in the positive case or a*conj(c) in the negative case. Constant nonzero multiplication has winding zero contribution by actual loop additivity. `integerWinding_conjugateLoop` proves conjugation NEGATES the original winding through the negative of the actual realArgument lift and the existing lift-independence theorem. The actual free-homotopy invariance then gives the claimed formula, including arbitrary initial lift phases. This is not merely a calculation on standard loops or a newly invented winding.

## Actual same-sigma disk coordinates

`actualFramingCoordinateNaturalityTarget_holds` and the expanded consumer start with the SAME actual d/S/E/sigma and TWO genuine `ActualIntegerFramingData d hd S E sigma` outputs D,D'. The sealed integer-framing packet already produces such records from the raw geometry. Neither a desired homotopy nor a naturality equation, orientation-preservation condition, sigma extension, or zero obstruction is a raw premise.

`actualCoordinateTransition D D' z` is EXACTLY new-coordinate map AFTER old-coordinate inverse in the SAME literal normal quotient fibre, promoted to a real CLE on ℂ. Composition order is D'.coordinates_z ∘ D.coordinates_z⁻¹, not its inverse. Actual source topology and actual real-linear trivialization properties are retained.

`actualCoordinateTransition_continuous` proves joint continuity on S×ℂ directly through the two original quotient-total-space trivializations and their inverses. It does not assume a continuous GL-valued transition certificate or assign S a fabricated manifold structure. `actualCoordinateTransition_original_boundary` proves its action on D.loop(u) is EXACTLY D'.loop(u), using the same original sigma.value(u).

`closedBoundaryContraction` is the actual source map (t,u)↦(1−t)u in the genuine closed disk. Its membership and continuity are proved, and `contractedBoundary` transports this through the SAME E. Zero time is boundaryBase E u; one time is the genuine diskCenter E. The internally constructed actualCoordinateTransitionHomotopy sends:

    (t,u) ↦ transition_(E⁻¹((1−t)u)) (D.loop(u)).

It is jointly continuous and nonzero because each actual fibre transition is invertible. It begins at D'.loop and ends at the CONSTANT center transition acting on D.loop. It does NOT assume that sigma extends across the disk: D.loop(u) remains a possibly winding, nonconstant loop at t=1. The argument therefore does not smuggle in the desired zero obstruction.

Consequently `same_sigma_signed_coordinate_change` proves:

    integerWinding D'.loop =
      orientationSign (actualCoordinateTransition D D' (diskCenter E)) * integerWinding D.loop.

The exported positive-determinant corollary gives equality; the negative-determinant corollary gives the negative integer. `coordinate_zero_iff_from_signed` derives the previous vanishing invariance directly from this stronger signed formula, rather than using that older result as a substitute. Both linear and actual disk raw consumer bodies are fully expanded and match the frozen targets.

## Actual proof/receipt map

- ConjugateWinding-002: negative real argument proves winding(conjugate c)=−winding(c), plus constant-loop/constant-product facts.
- RealLinearNormalForm-002: literal matrix determinant, determinant nonzero, actual normal form, correct imaginary-sign relation.
- RealLinearDeformation-002: explicit all-time nonzero deformation and actual free homotopy.
- LinearWindingNaturality-001: complete arbitrary real-CLE raw target and its positive/negative cases.
- CoordinateTransition-002: genuine joint native quotient coordinate-change continuity.
- DiskTransitionHomotopy-003: actual original-boundary identity, literal disk radial contraction and same-sigma transition homotopy.
- FramingNaturalityConsumer-001: full actual disk target, sign corollaries and BOTH exact expanded raw consumers.

The first combined CoordinateTransition attempt genuinely hit its 240-second watchdog. Its full attempted source, log and receipt remain preserved, including `attempts/CoordinateTransition-first-full.lean.txt`. No unchanged killed attempt was retried and no watchdog limit was raised. The actual continuity proof was split, explicitly typed in the literal NormalTotal space, and compiled successfully. The disk proof was separately localized under a 200K local heartbeat cap; its genuine radial-membership lemma removed the original dependent inline-subtype elaboration failure. These were compiler/engineering repairs, not changes of hypotheses or mathematics. All other failed attempts remain preserved and are not accepted as proof.

## Verification, downstream role and limits

Official Lean 4.35.0 receipts and the final all-owned public/private/generated standard-three-axiom/safety gate are source-bound in VERIFICATION.json. SOURCE_PINS.json names exact used actual integer-framing, winding-additivity and original-boundary suppliers. The frozen raw targets are unchanged. No imported-library rebuild, broad declaration census, whole-bank hash, new model, Git operation or foreign source edit occurred.

This supplies the signed coordinate-naturality layer needed to interpret a later genuine geometric boundary twist in fixed orientations (relative Euler/Whitney framing obstruction). It does NOT construct the canonical Whitney sigma, decide its original obstruction, change sigma to force zero, realize a geometric boundary twist, control relative prescribed framing, or prove DET, a Whitney move, marked 2/3 cancellation or full Poincaré. No equality of signed integers under orientation reversal is falsely claimed.
