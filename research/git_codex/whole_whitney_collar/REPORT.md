# Whole Whitney collar: author checkpoint 02

Task `CX-CODEX3-WHOLE-WHITNEY-COLLAR`; same scope continued after runner21070 timeout, per `CONTINUATION.md` at the user-reported integration pin `25bf2ee619098778755d8995e4a9f6f20d08a0f2`. No Git, model dispatch, push, foreign edit, predecessor rebuild, or library census was performed in this continuation.

**Status: genuine predecessor proofs author-compiled; the two raw whole targets remain OPEN.** This packet is neither a proof of `wholeWhitneyCollarTarget` nor of `wholeWhitneyFillingTarget`. No theorem with either target as its conclusion has been supplied. No successful collar, disk immersion, framing extension, or global whole-extension rank/injectivity assumption was inserted into either frozen raw target.

## Recoverable checkpoints

- `CHECKPOINT01.json`: the preserved source comparison, continuous filling transfer, actual ribbons, corner pieces, and lens-source pullbacks were exposed through `retained_network_corners_and_source_filling`. `RawWholeCollarConsumer-002` and `AuditWholeWhitneyCollar-001` passed (192 owned declarations). The checkpoint binds historical source snapshots; the raw consumer subsequently gained imports only.
- `CHECKPOINT02.json`: current accepted source/receipt/object bindings, including all new core calculations below. `RawWholeCollarConsumer-003` and `AuditWholeWhitneyCollar-002` pass. The final gate checks **278 declarations from all 18 owned mathematical modules**, including private/generated declarations. Only `propext`, `Classical.choice`, `Quot.sound` occur; owned axioms, unsafe, partial, and implementedBy are rejected. Probe and Audit are declaration-free diagnostic/gate modules, not omitted mathematical modules.
- `MANIFEST.json` binds all scope files after verification, excluding only itself. `evidence/accepted/` freezes the current accepted sources, receipts, logs, and objects separately from the live object paths. All failed build attempts and their source snapshots remain in `build/`.

The target files remain byte-identical to `TARGET_FREEZE.json`, `RIBBON_TARGET_FREEZE.json`, and `CORNER_TARGET_FREEZE.json`. The polynomial lens and its two corner-source maps were not modified.

## Actual new geometry

| File / passing receipt | What is proved |
|---|---|
| `CornerTubeOverlap.lean` / `CornerTubeOverlap-004` | Exact original-tube normal coordinates on each complete open corner germ; whole-map corner/ribbon overlap equations at both vertices; actual nonzero inward normal derivatives along nearby lower/upper edge portions. |
| `NormalFieldBridge.lean` / `NormalFieldBridge-004` | A real smooth, everywhere nonzero, globally bounded two-dimensional normal field connecting any two nonzero endpoint normals, constant for times ≤1/3 and ≥2/3. |
| `VariableNormalRibbon.lean` / `VariableNormalRibbon-008` | Smooth immersed ribbons of a single positive width in an original full tube, with a genuinely varying nonzero normal field; exact normal/base coordinates and zero-edge equations for all real edge times. |
| `ActualCornerRibbonBridge.lean` / `ActualCornerRibbonBridge-002` | Exact retained C4 NETWORK consumer producing both old corner patches, deriving all four normal vectors, and producing the two whole-edge immersed normal-bridge ribbons along the SAME original extensions in the SAME original tubes. |
| `CornerEdgeRibbons.lean` / `CornerEdgeRibbons-002` | Both corner-induced edge ribbons are smooth immersions on one actual positive-width open square, via genuine invertible linear source parameters; exact old arc edge values are preserved. |
| `TubeMapInterpolation.lean` / `TubeMapInterpolation-005` | A constructed smooth full-map interpolation in an actual original tube, on an open domain containing the entire equal-map locus; literal equal-map and coefficient-plateau equations; matching actual normal derivatives survive blending. This is not yet an immersion theorem for the interpolated map. |

All theorem names above lie in `Poincare4D.WholeWhitneyCollar`. The exact C4 geometry consumer is `retained_network_actual_corner_ribbons`; the source-filling consumer is `retained_network_corners_and_source_filling`.

### Normal-coordinate computation

For the original patch K(s,t) produced with simultaneous actual chart C,

```
normal_T(K(s,t)) = a + first(C(B(t)))
normal_S(K(s,t)) = b + second(C(A(s))).
```

After the actual smooth lens-source pullbacks, the zero-corner formulas use `t=y/(1-x)` and `s=x-y/(1-x)`; the one-corner formulas use `t=y/x` and `s=1-x-y/x`. These identities hold on the entire corresponding OPEN source images. The old chart and prescribed-patch formula supply them; they are not assumptions about a new ribbon.

The lower corner-induced ribbon is K(x-v,v), the upper is K(v,x-v); at vertex one the original edge time is reversed. Their inward normal germs are exactly the normal-coordinate curve of B(v), respectively A(v). Existing actual two-vector/chart regularity proves the derivative at v=0 nonzero, independently of the nearby edge time x. The full-map overlap equations use the frozen source coordinates and not just matching endpoint vectors.

### Nonzero normal bridge and actual ribbons

The bridge is a quadratic Bezier curve through a signed quarter-turn of the initial nonzero normal. Its determinant against that normal has a strict sign in the open interval; both endpoints are the prescribed nonzero vectors. Composition with the existing smooth transition gives constant tails. Compactness and the constant tails supply a global norm bound.

For the actual varying ribbon `(s,t) ↦ T(a+s*N(t),γ(t))`, regularity of γ forces a kernel vector's longitudinal component to vanish; nonvanishing N(t) then forces its transverse component to vanish. The actual original full-tube derivative transports this injection into the native ambient tangent fiber. The positive strip width is `(r-‖a‖)/(2*M)`, using the derived field bound M>0. No immersion/ribbon success field is a raw input.

### Actual full-map interpolation primitive

For two smooth maps P0,P1 into the same original normal product and a smooth coefficient θ∈[0,1], the constructed normal coordinate is the convex combination of their normal coordinates. Their sphere vectors are combined in E3 and normalized. The domain is exactly the open set where this sphere-vector combination is nonzero. Every point where P0=P1 lies in it. The normal coordinate remains in the original ball by its convexity. Normalization is proved smooth only away from zero and transported through the existing equality of the metric sphere and original norm-sphere atlas.

The constructed map equals P0 on θ=0, P1 on θ=1, and their common value throughout the equal-map locus. The derivative calculation `normal_blend_derivative` proves that equal normal velocities are preserved without requiring the coefficient derivative to vanish. **Neither rank on a whole neighborhood nor actual four-way collar gluing is asserted by this primitive.**

## Precise remaining geometric DAG

1. **G0 — raw weaker interface, OPEN.** The frozen `TubeArcData` contains a `SmoothCleanArcPair` whose injective derivative/injectivity is supplied on the closed interval. The old actual corner producer asks for whole-real-line injection/regularity. The exact retained C4 NETWORK consumer has the stronger facts and has now been proved. A proof for every raw `TubeArcData` still needs the appropriate local-neighborhood/reparametrization bridge; whole-real-line facts were not silently added to that raw target. This interface issue is separate from the remaining geometry even for the stronger network input.
2. **G1 — actual corner inward normals and local edge ribbons, DONE in the stated strong-network scope.** Both corner pullbacks, exact full normal formulas, nonzero normal velocities, linear edge ribbons, and literal local full-map overlaps are proved.
3. **G2 — connect normal directions and construct genuine whole-edge ribbons, DONE in the stated strong-network scope.** The original endpoint normal vectors are joined by actual smooth bounded nonzero fields and actual uniformly thin immersed ribbons on the same tube/source extensions. Their normal fields match endpoint normal directions on tails. The nonlinear corner normal-coordinate germ is not yet equal to the affine ribbon germ.
4. **G3a — actual full-map interpolation primitive, DONE.** `actual_tube_map_interpolation` constructs the map and proves smoothness and all plateau/common-value equalities on its genuine open domain. `normal_blend_derivative` supplies the normal first-derivative calculation.
5. **G3b — apply this primitive to the FOUR actual corner-to-edge joins, OPEN.** Lift each corner-induced ribbon into the matching original tube on a common actual source neighborhood. Choose the actual edge cutoffs and regular transverse source scale, link the four corner normal curves to the derived bridge fields, and prove the complete original edge equations and literal corner/central plateau agreements for these particular interpolations. The generic constructed primitive alone does not provide this application or its rank statement.
6. **G4 — rank-preserving compact gluing, OPEN.** Prove the particular interpolated maps have rank two on each complete edge (using the now-derived normal derivatives and original longitudinal regularity), then obtain one positive neighborhood width by rank openness and compactness. Choose the lower/upper source neighborhoods disjoint away from the two corner neighborhoods, establish every cross-overlap equality, and glue into ONE actual N/H containing the COMPLETE frontier of the frozen lens. This node must construct `WholeCollar`; it cannot take one as an input.
7. **F1 — exact source comparison and continuous source transfer, DONE.** `LensSourceComparison-003` and `LensFillingTransfer-003` preserve exactly the old `circleTime` parameters and correct old branches, including both vertices. The transferred filling is D∘E with both whole original edge values. E is topological; no smooth round-disk parametrization is claimed.
8. **F2 — insert an ACTUAL completed whole collar into the same continuous filling, OPEN here and separately assigned to CLI4** (`CX-CODEX4-COLLAR-FILLING-INSERTION`). Its legitimate upstream collar input does not discharge our G3b/G4. This scope does not duplicate that helper or claim it has passed.

Thus `wholeWhitneyCollarTarget` and `wholeWhitneyFillingTarget` both remain OPEN, including for the strong network consumer until G3b/G4 and F2 are assembled. No conditional whole-target success wrapper was introduced.

C2 owns manifold-relative interior analytic smoothing/immersion. C4's original signed smooth arcs and endpoint geometry are reused, not re-proved. Actual Whitney-section comparison/obstruction, any required boundary twists, framed immersed disks, embedded disks/DET, Whitney moves, geometric cancellation, the same-W proper product, and the final Poincare theorem remain outside this checkpoint. A corner normal-quotient basis is not a Whitney framing. No globally Boundaryless W is used.

## Build and evidence limits

Every accepted module was author-compiled with the official Lean 4.35.0 executable named in `environment/environment.json`, finite 8,000,000 heartbeats, a 240-second / 5-GiB RSS self-watchdog, and preserved numbered source/env/log receipts. Only current scope modules were built; dependency objects were consumed read-only. The selected receipt inventory in `CHECKPOINT02.json` identifies current source-matching success rather than merely the numerically last attempt (notably C4TubeRibbonConsumer selects -002 after the preserved failed -003 experiment).

The final gate's wrapper is archived by SHA; current accepted evidence is copied immutably into `evidence/accepted/`. Earlier receipts record then-current wrapper hashes and exact compiler commands; not every historical whitelist-only wrapper revision has an archived byte copy. No claim is made that those historical wrapper hashes equal the final wrapper. All their source snapshots, environment snapshots, logs and receipts are preserved. Failed diagnostics are retained and are not counted as passing proofs. The earlier runner-level timeout was distinct from a Lean self-watchdog failure.
