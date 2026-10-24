# Actual oriented cap signs on the original compressed sphere

Task CX-ACTUAL-COMPRESSION-CAP-SIGN. The original open-region target was frozen at82dd059e1 and the strengthened CLOSED-region target at2a06add35. Their mathematical statements are in CapSignTarget.lean and CapSignClosedTarget.lean. `actualOpenCapSignTarget_holds` and `actualClosedCapSignTarget_holds` have actual current-source official Lean4.35 compilation receipts. Final `AuditCapSign-001` passed: 42 owned declarations (12 generated), transitive closure 89,284, exactly propext/Classical.choice/Quot.sound, no unknown constants or unsafe/partial/implementedBy definitions. All nine final module receipts have exit 0, zero warnings and current source/object/log hash matches; see VERIFICATION.json. Independent semantic review remains pending at the assembly milestone.

## Real mathematical result

The input is the original tree/no-terminal-vertices data, original incoming torus/chart/generator, and original allowed phase parameters. The output uses ONE actual rounded compression sphere, with its existing smoothness and native immersion proof. For EVERY point of the lower closed deep cap (height ≤−1/2, original cap-coordinate norm ≤1−ε/2), the literal source reflection supplies the paired point on the upper closed deep cap. A strict interior witness is constructed at the actual pole, so this is not vacuous.

At these two actual source points, the proof constructs native tangent vectors whose images under the original sphere-inclusion derivative form POSITIVE frames for outward-normal-first orientation in the ORIGINAL E3 coordinates. Positivity is proved by the determinant calculation 1/height and the sphere equation; a negative orientation certificate is not an input. The two derivatives of the SAME actual compressed sphere have equal first columns and opposite second columns. With any fixed opposing sheet matrix in their common target coordinates, their computed local coefficients are therefore opposite. The already proved `ActualIntersectionSign.localSign_first_reversing` is consumed, not rebuilt.

The cap-coordinate chain rule and actual tangent-space range supply these true source vectors; the proof does not replace a tangent vector by an arbitrary matrix column. The common image equality is retained. Native tangent-space comparisons use explicitly typed model-coordinate equalities to avoid elaborator instance mismatch, with no changes to the theorem's data.

## Boundary included

`closed_ball_native_jet` proves that two differentiable manifold-valued maps agreeing on a positive-radius closed complex disk have the same full native derivative even at its edge. It uses the disk's convexity, nonempty interior and unique differentiability, then the manifold within-derivative comparison.

`jointCap_closed_jet` actually applies that result to the constructed joint cap and its ORIGINAL filling disk. The phase bump's support boundary is included. `marked_joint_cap_jet` then transports this through a proved local marking of the SAME source sphere. Because the rounding threshold b is strictly below1/2, even height=±1/2 is inside a genuine constant-profile neighborhood. Thus the strengthened theorem includes the entire closed deep-cap region, not merely an open subset. The earlier open proof remains available.

## Precise remaining obligations

Source: Freedman1982 Lemma4.2, printed page388. This closes the oriented-coefficient leaf on the closed deep caps. It does NOT prove:
- exclusion or classification of ALL intersections in the remaining outer collar/transition region;
- a transverse perturbation separating the duplicated cap sheets, or preservation of the ledger under that perturbation;
- finiteness of all intersections with a particular opposing surface;
- equality of fundamental-group labels / null-homotopy of the associated Whitney loops;
- a global algebraic dual, a geometric dual, prescribed framing, embedded Whitney disks or DET.

At nontransverse matrices the existing coefficient is zero. The theorem does not manufacture transversality from a sign identity. No ambient global orientation instance is inferred: the paired coefficients are computed in the same target coordinates at their common point. Opposite signs persist under a common choice of target orientation; the global intersection-form consumer still needs its actual data.

The same-witness issue is retained: do not combine independent existential calls to the old retained-cylinder and new cap-sign theorems by silently identifying their spheres. A later whole-sphere assembly must select the original rounded sphere once and consume the explicit derivative/frame/marking helpers on that same data.

## Verification and provenance

The source sphere, actual rounded compression, cap coordinate derivative and generic local-sign algebra are reused prior results. `CapPairingCompletionCharts` from932b28e05 remains an explicit imported compatibility restoration for the diagnosed same-basename chart collision; no old library bank was rebuilt or changed. Failed elaboration attempts and their receipts are preserved; they are not accepted mathematics. Independent semantic review of this new assembly is pending. The full Freedman/Poincare goal remains OPEN.
