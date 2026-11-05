# Same original ieSet: local residual signs to global actual-g coefficients

**The exact original ieSet already has a genuine global ambient orientation producer. The missing next leaf is a true fixed-chart/global coefficient dictionary with a locally constant computed gauge.** One bounded generic raw suffices. This SPEC is readonly DESIGN, not proof, compilation, or independent acceptance of inherited proofs.

Exactly 15 primary providers were tightly read, plus two necessary exact API references: old original carrier/caller excerpts and the current frozen NativeSigns contract. Earlier archived SignSPEC and product-orientation dossier were consulted as design references. Source-body reading has stopped. Only SPEC.md and SPEC.json are written; no compiler/proof/env/Git/network/model actions occurred.

## Existing SAME-original orientation

Import `OriginalIncomingOrientationMain`. The actual theorem is:

```lean
Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds :
  ActualOriginalIncomingOrientation.originalIncomingOrientationTarget
```

Its exact selected raw is:

```lean
∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  Nonempty (DifferentialGeometry.ManifoldOrientation JFour
    (ieSet T (T.children 1 w).1) 4)
```

The Main actually discharges the physical-family premise using `ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget_holds`; AssemblyCore applies the real `localFamilyOrientationTarget_holds` to that SAME ieFamily. The conditional IncomingNativeOrientationCore reduction is not mistaken for the final producer. Current first Main source SHA **56d362abb1d5b868585b815a39c3b0068c3ee77545d80d74d45fd60c32a43f58**, selected object SHA **2932c1e8387c7af658e407eac6001cf06ba8f56f3b5dc4ba1819533cb625a50a**, exact successful Main002 receipt. Thus no new orientability or positive-transition input belongs in the original caller.

The existing `OriginalMaskedSphereReady` and pair caller use precisely these same `letI` instances, T/hT/w, and `g : ℂ → ieSet ...`. Choose one oX under those instances before every hit/parameter and retain it with the entire old tuple. Do not reselect F/g/cap/G/χ/e/r/profiles.

`ActualRegularLevelOrientation.actual_original_orientation_from_realization` is also real and internally derives puncture simple connectivity. Its output is on **FullLevel U R.function c**, another actual carrier. It cannot be substituted for ieSet or create an unproved identification of these ambients. It is not needed here. No new working-level simple-connectivity assumption or full product theorem is inferred.

## Actual sources and sign convention

The current native dictionary already accepts **S : CellBoundary 3 → X and actual g : ℂ → X**, with actual mfderiv and equality transport into S(p)'s same physical tangent fiber. Sphere frames are genuinely outward-positive in `ActualCompressionCapSign.positiveFrame`; g uses canonical complex orientation `(1,i)`. Restricting the ledger to an expanded subset of ℂ does not change this source orientation or replace g by a sphere.

Selected `ActualSheetCoefficients.meetingCoefficient/actualSheetCoefficient` are LOCAL-chart coefficients of TWO `C(SphereTwo,X)` maps. They are neither the requested global coefficient nor an API for the current g by type coercion. The next leaf should directly define the actual sphere×plane coefficient below. Any later frontend requiring two SphereTwo maps still needs its real source-carrier/germ/orientation bridge; no completion of g is manufactured here.

The actually selected `NativeOrientationTarget` is codex-2. It defines `standardNativeOrientation` as the ordered Pi4 orientation transported back through `euclideanCoordinates4.symm`, and `nativeOrientationCorrection oX x` from the genuine smooth ambient orientation. This pointwise native correction alone is NOT known continuous through changing preferred charts. The product with the actual fixed-chart determinant is the correct gauge to prove locally constant.

## One exact bounded raw proposal

Proposed new exclusive scope `actual_native_chart_global_sign_bridge`, modules NativeChartGlobalSignBridgeTarget/Core/Main, is a suggestion only, not a claimed lease. The following NEW DESIGN names are not existing compiled constants. Add the same X topology/chart/manifold variable section and CellBoundary/Manifold openings as the current native targets. Official elaboration belongs to the future raw-first lease; none was run here.

```lean
-- DESIGN ONLY. New names, no compiled/proved claim.
-- Put X/topology/chart/manifold variables around definitions as in current targets.
open ManifoldRelativeImmersion (JFour IPlane ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeChartMixedCoefficient ActualNativeOrientationNextSpec
open ActualIntersectionSign ActualImmersionSelfPairs
open ActualSphereCoorientationIndex TransverseSphereIntersections

def sphereNativeColumns (S : CellBoundary 3 → X) (p : CellBoundary 3)
    (u w : EuclideanSpace ℝ (Fin 2)) : SheetMatrix :=
  Matrix.of fun i j => euclideanCoordinates4
    (mfderiv SphereModel JFour S p (if j=0 then u else w)) i

def planeNativeColumns (S : CellBoundary 3 → X) (g : ℂ → X)
    (p : CellBoundary 3) (y : ℂ) (h : S p=g y) : SheetMatrix :=
  Matrix.of fun i j => euclideanCoordinates4
    ((tangentTransport h.symm).toContinuousLinearMap
      (mfderiv IPlane JFour g y (if j=0 then 1 else Complex.I))) i

def orientedSpherePlaneCoefficient
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X)
    (p : CellBoundary 3) (y : ℂ) (h : S p=g y)
    (u w : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  nativeOrientationCorrection oX (S p) *
    localSign (sphereNativeColumns S p u w) (planeNativeColumns S g p y h)

def actualChartMatrix
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : X) : AmbientMatrix :=
  Matrix.of fun i j => complexPairCoordinates
    (mfderiv JFour ICoord c x (euclideanCoordinates4.symm (Pi.single j 1))) i

def actualChartOrientationGauge
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : X) : ℤ :=
  nativeOrientationCorrection oX x *
    ((SignType.sign (actualChartMatrix c x).det : SignType) : ℤ)

def nativeChartGlobalSignBridgeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞),
    (∀ x : c.source,
      actualChartOrientationGauge oX c x.val=1 ∨
        actualChartOrientationGauge oX c x.val= -1) ∧
    IsLocallyConstant (fun x : c.source=>actualChartOrientationGauge oX c x.val) ∧
    ∀ (S : CellBoundary 3 → X) (g : ℂ → X)
      (p : CellBoundary 3) (y : ℂ) (h : S p=g y) (_hc : S p∈c.source)
      (u w : EuclideanSpace ℝ (Fin 2)),
      orientedSpherePlaneCoefficient oX S g p y h u w =
        actualChartOrientationGauge oX c (S p) *
          nativeChartSphereFrameCoefficient c S g p y h u w

```

This uses actual oX and both actual sheet derivatives, the SAME native tangent fiber, the exact real ordered coordinate convention and actual source pair. It is not a label wrapper accepting a desired sign. No successful determinant, frame compatibility, gauge constancy, or coefficient identity is input. Since c is an actual partial diffeomorphism, its derivative at c.source is invertible. The matrix sign is a genuine unit.

The equality direction is intentional: fixedChartCoeff = sign(det dc)·nativeCoeff, while globalCoeff = nativeOrientationCorrection·nativeCoeff. Because sign(det dc)²=1, globalCoeff = gauge·fixedChartCoeff with the written gauge. Negative BOTH g columns in a difference derivative are an even operation; swapping the two 2-planes is also even. Neither introduces the lower minus. That minus is the genuine outward sphere-source law already proved by L1.

## Actual proof route and its precise remaining work

First prove the pointwise matrix identity and unit gauge using the actual derivative CLE at c.source, actual native-to-real coordinates and existing IntersectionSign determinant/source/ambient algebra. The dictionary is valid for arbitrary written frame vectors; it does not assume their compatibility. Existing compiled nonsingularity/coordinate helpers may be reused where useful; do not redo the native rank or g chain-rule leaves.

For locality, use existing `ActualOrientedPlumbingSigns.ambientSmoothOrientation` / `smoothOrientationOfManifoldOrientation`, then pull back through the actual inverse chart on its open c.target with `pullbackSmoothOrientation`. The actual inverse chart supplies the required native smoothness and derivative bijectivity. Compare that genuine smooth orientation with the constant ordered complex-product orientation. `openEuclidean_orientation_locallyConstant` and/or `smoothOrientation_agreement_locallyConstant` prove local constancy of the genuine comparison. Identify its actual value with the computed gauge, then transfer to c.source. Constructing the real partial-chart restrictions and this pointwise identity IS the missing leaf, not an assumed input or an already existing wrapper.

An optional route uses existing `freePullbackOrientation/freePullback_zero_eq` if an actual G-to-FreeImmersion adapter is explicitly provided. No such adapter or connectedness of all G.Omega is assumed by this SPEC. The direct inverse-chart route avoids it. Never prove locality by assuming that each preferred-chart correction factor is individually continuous.

## Exact downstream original consumer DAG

The current frozen API `ActualMaskedResidualNativeSigns.maskedResidualNativeSignsTarget` outputs charts_j and ν_j before ALL small v, exact source control for both sheets, original e restricted by inc, genuine native unit signs, and actual outward lower−ν_j / upper+ν_j germ coefficients for ALL positive frames. Its supplier is an active separate author task: consume its Main only after actual compilation, not merely from this raw or this SPEC.

For each same original label j define the actual ambient path

```text
γ_j(v) = g ((eSmall v j).val.2) ∈ (charts j).source.
```

The same he and native smooth g give continuity into that real source. A positive normal ball is connected. The new leaf therefore gives one computed δ_j = gauge(oX,charts j,γ_j(0)) ∈ {−1,+1} before ALL v. The same constant applies to γ_j(v) and γ_j(−v), since both are evaluations of this SAME connected parameter family, sharing the zero old image by he0. It does not require continued lower/upper endpoints to coincide or be reflections.

Set μ_j = δ_j·ν_j. Apply the actual derivative dictionary to the SAME S(v), same g, same qLower/qUpper and actual right feet of the retained whole ledger. For ALL outward-positive frames:

```text
globalCoeff(oX,S(v),g,qLower(v,j),rightFoot(e_v j))  = −μ_j,
globalCoeff(oX,S(v),g,qUpper(v,j),rightFoot(e_−v j)) =  μ_j.
```

These all-positive-frame output identities prove frame independence AT THE ACTUAL residual incidences, rather than require a favored frame. Do not force δ_j=+1 or require δ independent of j. The formulas persist along ±t·v because t∈[0,1] stays in the ball. Empty J needs no chosen hit; δ and μ are empty functions. If combining parameter radii with the existing whole ledger, restrict the SAME e/G/χ/S/profile tuple, preserving every original field, rather than obtain new witnesses from a second existential call.

Original specialization has no new outer oX/sign/orientability premise: obtain oX from the genuine original T/hT/w producer internally, consume the genuinely completed local signs and new dictionary, and append these outputs to Root's SAME whole tuple. Root's active original whole-ledger proof is disjoint and is not duplicated by this SPEC.

## Supplied inputs and real frontier

| Item | Actual status |
|---|---|
| SAME original ieSet native atlas and actual g | Existing original carrier and full tuple |
| SAME ieSet ManifoldOrientation | Existing actual T/hT/w producer, not missing |
| g source orientation | Canonical complex `(1,i)`, no SphereTwo replacement |
| Actual outward sphere-cap source signs | Compiled L1, exact S/q/germ data |
| Per-j fixed native signs/source rooms | Current frozen NativeSigns API; actual supplier completion must be checked |
| Global coefficient/chart gauge identity and gauge locality | New bounded raw above; UNPROVED by this SPEC |
| Original full-tuple assembly | Root-owned active consumer |
| Reserved-unit global sign | Separate native-unit task, not supplied here |
| SphereTwo-only/global Whitney frontend if demanded | Separate true source/germ/orientation bridge |

The result would prove ordinary integer opposition of each actual residual pair. It does NOT erase the reserved ledger point, determine its coefficient, supply working group-ring labels or clean Whitney arcs, compute Whitney winding, prove a framed/embedded Whitney disk, establish DET/Casson standardness, or complete original Poincaré. Pairwise sum zero in ℤ is not Whitney-zero or group-ring cancellation.

## Source and first-provider pins

Reference resolver is the actual NativeSigns environment `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_masked_residual_native_signs/environment/environment.json`, SHA `c3d58e0d725e1e8a446dd0bfb8423213b1b99bbe354533f633d1523caae916a6`, inheriting the unchanged Feet environment 46e55ddf4b6b4a186c4bc95cee9cf73e206db10a3553d22e1c77709c43716875. SPEC.json records every actual first object, resolved destination, exact source SHA, matching successful receipt, historical limits and the two API supplements. All fifteen primary selected current source/object digests match an existing successful receipt. These are metadata checks, not a fresh compile or whole-chain proof acceptance.

| # | Primary module | Source SHA-256 |
|---|---|---|
| 1 | `NativeChartMixedCoefficientTarget` | `af50177e5a3d460733ecaaec4c92fc6404716cac0837f2a0bf31ef88d9783b1f` |
| 2 | `OriginalIncomingOrientationTarget` | `fd85984a32d2ea6b2235c112f4cede335d1660ec267812972de3e5820a45488e` |
| 3 | `IncomingPositivePhysicalChangesMain` | `b7fc59391cd330a1f7961cdc623b037679a6190f90b9caa8c793d33796d6f722` |
| 4 | `IncomingNativeOrientationCore` | `2beacdfd003d07df3494cfeb6fbdb28f682745d43de6799e94669d122b822a71` |
| 5 | `RegularLevelOrientationOriginal` | `e462734423cf9112a49d584c56deac39cd751611d76ff1dac9d3d4035bf9b526` |
| 6 | `RegularLevelOrientationConsumers` | `f0e517d46e8a81242df4a76b8beee4bbec8a9426345968bba06a51958bb01a37` |
| 7 | `NativeOrientationTarget` | `8763b48f4bd5976883f52e09381ff50bbcfd80d92a91e747f556ff4347c6383c` |
| 8 | `ActualIntersectionSignTarget` | `a0617253835ca3dba9fdca964eb1c2c417c19e3319c1909f58ef7ba83eb3d064` |
| 9 | `ActualIntersectionSignAlgebra` | `a1494fe1e43249d6f1c1e64e2119a171237403645c4577f80e12f1a43097837c` |
| 10 | `OriginalIncomingOrientationAssemblyCore` | `c3bf9ec47e3544183677017dc4d1498e9258e24969f5cf390dd05f4578d7200d` |
| 11 | `OriginalIncomingOrientationMain` | `56d362abb1d5b868585b815a39c3b0068c3ee77545d80d74d45fd60c32a43f58` |
| 12 | `ActualSheetCoefficientTarget` | `4b39324f90b3d47e8b188f57eb958018a55063d879b12313d6a0f1ac8e9f321a` |
| 13 | `DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible` | `b2d70c2f07698e456e6a59d93b3b6243d53290c9a0c56d97c6d962e3ba71367a` |
| 14 | `DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison` | `174ef2361ae72ecdce1d85266f00420575ef8e69463529336b754c6b4c1627da` |
| 15 | `FreePullbackOrientation` | `64c39c74f63c658e12a4cde10962b6d8d590e53780a7b80243aea16ec2642e00` |

SmoothOrientation first providers are the existing signed-corner supplier_overlay objects resolving to codex-4 dependency objects; exact receipt/object matches are pinned. No namespace or donor substitution was made. Regular-level and IntersectionSign legacy receipts lack exact driver/immutable environment fields; those limitations remain. The selected NativeOrientationTarget is codex-2, not a desk same-name substitute.

Root should separately lease one fresh scope and freeze its actual environment, own2 plus the ENTIRE finalized NativeSigns prefix and unchanged aliases. Add only absent required providers after the complete prefix with explicit Root authority. This SPEC changes no environment and claims no lease. Proposed future official first command after that lease exists:

```sh
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_native_chart_global_sign_bridge/environment/build.py NativeChartGlobalSignBridgeTarget
```

Root then freezes the actual zero-warning raw/full literal before suppliers. Preserve actual 240s/8GiB/8M guards and all failure/snapshot/receipt history; complete Main/gate/source binding. No ordinary review wait is needed once the genuine compiled supplier is ready. This SPEC proves none of those future targets.
