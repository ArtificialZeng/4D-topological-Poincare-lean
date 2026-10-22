# Actual meridian local normal form — independent milestone review

**Scoped verdict: PASS for N4a and N4b only.** No mathematical defect was found in their frozen targets or accepted proofs.

Immutable report: `36b4290e588b3cb3776c9a6b2d83ef476a07389b`; N4b core: `686f421ae7c29ec076c4aece0cd30e42c7c6a811`.
Author scope: `claude-q/research/git_claude/actual_meridian_local_normal_form`.
Reviewer did not author these proofs. This review inspected the literal target/proof/gate modules, six successful receipts and their source/object bindings, named object pins and unchanged N3 sources. It did not rebuild the library or edit the author.

## Interface results

The four principal names are in `Poincare4D.ActualMeridianLocalNormalForm`.

| Interface | Result | Exact proven scope |
| --- | --- | --- |
| `cutLevelTubeTarget_holds` | PASS | A genuine open smooth incoming tube at arbitrary actual cut `c−δ`, from the original index-three chart, with explicit inverse, same-band transport, smooth closed embedded zero slice and physical-end protection. |
| `cutTubeRawTarget_holds` | PASS | Uses the chosen actual N3 cut/trace/band/map/Θ3; derives actual level placements and `κ3 < (9/8) handleRadius`; preserves the complete stated Θ3 forward/readout and incoming adjunction-gluing laws on the original closed incoming face. |
| `localMeridianGraphTarget_holds` | PASS, conditional on a genuine local transverse meeting | Derives invertible normal-reading derivative, a genuine smooth partial inverse, exact original graph/center/inverse laws and **both** graph parameter maps smooth on the open inverse target. |
| `meridianRawTarget_holds` | PASS, conditional on a genuine local transverse meeting | Uses the literal old belt zero section and N4a's actual transported attaching zero section; returns the local graph with selected `0<ρ<κ2`. Its exact exported conclusions are narrower than the generic target as detailed below. |
| N4c / N4d | MISSING in this packet | Supported local straightening / whole original fixed-radius marked matching. |
| N5 / N6 | MISSING in this packet | Global singleton transverse incidence / actual relative cancellation. |

## N4a: correct height, strict margin and original markings

The former fixed-height attaching tube is **not** substituted for N3's cut. The new map is literally
`D3.χ (attachingModelPoint (sqrt (2δ3)) n m)` with `δ3=C3.scales.cut.δ=b3/4`, so its source level is `c3−b3/4`. The old `c3−handleHeight D3` need not lie in the certified band and is not used.

`toIndexThree` only transports type indices and critical-value equality; the accepted lemmas identify its χ, handle radius and height with the original chart. Let `m=min D3.R D3.smoothRadius`. The proof uses `handleHeight=m²/16`, `handleRadius=m/4` and actual `δ3<handleHeight/2`. Hence `λ²=2δ3<m²/16` and, for `‖n‖<(9/8)handleRadius`, `λ²+2‖n‖²<m²/4`. `cut_inside` proves this strict chart margin; it is not an input.

The tube's range is independently specified as the original inverse-chart region. Its actual inverse uses the original positive coordinate and normalized negative coordinate; both inverse laws and native C∞ regular-level smoothness are proved. This is a real diffeomorphism, not an assumed successful tube.

For the closed original incoming radius, `κ3=handleRadius(D3)·s3` and `s3≤1` give `κ3<(9/8)handleRadius(D3)`. The raw theorem derives both band placements from N3, transports by the **same B3**, retains its explicit forward/inverse equations and compares the original Θ3 parameters with the actual N3 trace point and incoming gluing equation. No global N5 premise is used in N4a.

The original chart's physical interiority is internally discharged in the raw application. Boundary-point classification excludes both ends, and the genuine band flow's exact end-membership equivalences retain this protection after transport. The sphere zero section is smooth and injective; compact S² into the T2 level gives its closed embedding.

## N4b: native transversality really produces the inverse

The input is actual `MeetTransverseAt`, namely complementary tangent images in the same physical level fibre, with its equality-certified transport. It is not algebraic intersection ±1 or a supplied inverse/graph.

The proof carries that complement through the actual chart/tube derivative equivalence, obtains the complement of the vertical coordinate plane and represented attaching derivative, and uses the existing normal-projection complement theorem to prove surjectivity of the actual normal reading. Equal two-dimensional fibres give invertibility. The native inverse-function theorem is applied on the actual open sphere domain `normalDomain O σ hσ`, a boundaryless two-manifold; it does not assume all W or the four-dimensional level is boundaryless.

The resulting partial diffeomorphism R agrees with the actual normal reading on its source. Its graph `h(n)` is the actual second coordinate of `T2.symm(σ((R.symm n).val))`, not independently chosen graph data. The inverse/center equations preserve the original sphere parameters.

### Exact consumer boundaries for N4c

1. The **generic** target explicitly returns C∞ of both `m(n)=(R.symm n).val` and `h(n)` (`MeridianTarget.lean:79–81`). The **raw** target explicitly returns only C∞ of m (`:157`). Smoothness of h for these same witnesses can be derived from R's smooth inverse and the existing `normalCoordinates_smooth`; it is not already a separate raw conjunct.
2. The graph equation includes `hn : ‖n‖<handleRadius D2` (`:146`). The expanded GateMer disk consumer also keeps hn. The raw bound `ρ<κ2` is not an explicit `ρ<handleRadius D2` field; a downstream proof should derive the necessary bound or select a smaller radius below both. No fixed-radius whole-tube conclusion follows.
3. N4a's raw projection returns its listed complete Θ3 forward/face-readout/gluing identities, **not every N3 conjunct as a single record**. N3's unchanged theorem still has the other markings/all cells. Further assembly must retain the same selected witnesses when recovering those fields, rather than independently selecting another N3 output.

These are honest interface limits, not refutations of N4a/N4b. They were sent to the coordinator before its N4c contract was finalized.

## Formal/provenance evidence

- Both raw target files match their pre-proof Git freezes (`ee6a2dd97`, `48af1ec50`) and successful freeze receipts; proof-build start times follow the corresponding target build.
- All **6 official Lean 4.35.0 builds** exit 0 with **0 warning/error headers**. Current sources, snapshots, logs, receipts and objects match the immutable author snapshot and recorded hashes.
- GateMer scans **90 declarations**: **79 new N4** and **11 unchanged N3**. Module counts: 12+45+17+5+9+2. There are **3 private**, **45 internal**, and **45 private-or-internal** declarations (private is a subset here).
- Every scanned declaration has only `propext`, `Classical.choice`, `Quot.sound`; the gate rejects axioms, unsafe, partial and `implementedBy`. Key theorem axiom queries pass.
- Printed ALL90 covers the four mathematical N4 modules and two mathematical N3 modules. Verification-only GateCT/GateMer examples themselves are outside that census; their literal source and successful compiled receipts were separately checked. No claim of a broader census is made.
- **18 named consumed object hashes and actual first resolutions** match. These pins primarily bind object bytes, not a newly reconstructed source/receipt history for every external dependency. Both N3 source files remain byte-identical to their earlier author snapshot `f63b51e00cfedb2f5899f8920b96c8b8a7c5fea1`.
- Six preserved exploratory probe logs remain distinct from the six successful official builds; exploratory errors are not silently described as official successes.
- The wrapper enforces a 240-second wall timeout. It **does not measure or enforce RSS**, so this review makes no memory-cap claim.

`REVIEW.json` contains exact source/receipt/object pins, warning facts, census counts and consumer limits.

## Unproved conclusions

This milestone does not produce a global singleton intersection, prescribed normal framing, compactly supported ambient straightening, full fixed-radius meridian square, relative 2/3 cancellation, proper product or the full topological Poincare theorem. Local transversality and a local graph must not be reported as those results.
