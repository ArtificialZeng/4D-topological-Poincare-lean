# SAME original middle Whitney collar: actual native twist-room producer

Status: **SPEC_READY; no new Lean theorem in this specification scope.** The next C2 task is an actual parametrized room for the same original disk and sheet, independent of C1's local-index proof. It must PRODUCE the chart and inverse, not accept an already flattened pair. A full original disk replacement is a subsequent leaf.

## 1. Why this target has genuine existing inputs

Keep the exact original telescope from `SameRichTarget.lean`: X with model `JFour`, original tubes `O,T,Q,S`, a,b,A, selected γL,γR and `E : OpenTwoMatchedEdges ...`, SAME `W : OpenWholeCollar ... E`, original filling F and `B : ProtectedGenericDisk W.collar F N`.

Let `P := E.edges.F.P`, `n(t):=P.normal t`, and choose the fixed original parameter `t₀=1/2`. All the following are ALREADY supplied, not new successful-room assumptions:

- `E.edges.F.width_pos`, `width_small : width≤1/12`; hence t₀ belongs to the middle interval `(width/2,1-width/2)`.
- `W.lower_middle` (`OpenEqOnRestrictions.lean:76`) is equality on an OPEN subset of the SAME lens-source plane, to the middle ribbon after `lowerRibbonSource.symm`.
- `B.frontier_K`, `B.eq_open` (`SameRichTarget.lean:90–101`) give equality of SAME beta with SAME whole collar on an open neighborhood of the entire actual frontier.
- `P.normal_eq`, `P.base_eq` (`IntervalBridgeRibbon.lean:182–183`) give the exact full inverse-tube coordinates, not just a first-order line.
- `P.normal_smooth`, `normal_ne_zero` (`:169–170`) give the smooth nonzero original disk inward normal field.
- `actual_ribbon_curve_smooth P` and `same_original_left_gamma_regular A E` (`SameOriginalGamma.lean:26,45`) derive native smoothness and interval rank of the SAME γL. No all-real immersion hypothesis is required.
- `E.edges.F.left_arc` gives `normalSlice O T a (γL t)=A.arcs.leftExtension t` pointwise.

Therefore, after choosing one smaller positive δ, for |t−1/2|<δ, |σ|<δ,

```
beta(planeCoordinates.symm(lowerRibbonSource(σ,t)))
  = T(a+σ*n(t), γL(t)).val.
```

The normal-ball membership proof is part of the existing ribbon domain. Derive this equation, don't add it to the raw assumptions. The left side is the ORIGINAL beta and ORIGINAL source map, not a new isomorphic replacement disk.

## 2. Concrete construction that respects the canonical sheet-normal direction

Define y(t)=(γL t).val in the actual E3 and

```
c(t) = canonicalSphereCross(y(t), D y(t)(1))
gammaStrip(t,v) = normalize(y(t)+v*c(t)) : CellBoundary 3.
```

Here normalize is literal division by the E3 norm with the unit-sphere membership proof. This is the original unit `CellBoundary 3`; verify that radius convention from its existing definition. Orthogonality `inner y c=0` and ‖y‖=1 give ‖y+v*c‖²=1+v²‖c‖², so the denominator is nonzero for ALL real (t,v). Smoothness follows from the smooth original curve and its actual derivative. At v=0 it equals γL t, and its ambient ∂v is exactly c(t), not an arbitrary complementary vector. At t₀ the two native columns are the actual original velocity and canonical sphere normal, linearly independent by the existing canonical-normal producer. Prove the literal native derivative and obtain a smooth local inverse on an actual open neighborhood of (t₀,0).

Do not silently replace this with a chart complement fixed only at t₀: the downstream complete-frontier prescription is a field along the whole interval. A chart-coordinate formula `chart.symm(chart(γ(t))+v*chartDerivative(ν(t)))` is also admissible if it proves the SAME full interval value and actual canonical derivative, with domain and smoothness established. The normalization formula is a direct recommended construction, not already Lean-certified here.

Use the actual quarter-turn `J n=normalQuarterTurn n` in the original E2. Its two columns n,Jn are independent for every t because n(t)≠0; no arbitrary new frame is accepted. With FOUR coordinate order `(t,v,σ,w)` define the actual target map

```
Φ(t,v,σ,w)
   = (T( a+σ*n(t)+w*J(n(t)), gammaStrip(t,v) )).val.
```

Near (1/2,0,0,0), this lies in the original tube domain. Its derivative is invertible: sphere columns give an actual 2D basis; the normal columns n,Jn give an actual 2D basis; triangular cross terms do not affect invertibility. The entire construction takes place in the original boundaryless normal PRODUCT, then composes the original T and open inclusion into X. **Do not assert `[JFour.Boundaryless]` or infer that all of X is boundaryless.**

## 3. Raw target to freeze (native model and full marks retained)

Use a NEW namespace `Poincare4D.ActualNativeTwistRoom` and NEW scope `actual_native_twist_room`. Reuse C2's `Four := Fin 4→ℝ` and its coordinate order; use a checked continuous linear equivalence when importing E2×E2 IFT APIs. The author should freeze the following structure's real Lean elaboration before Core; this document's notation is a specification, not claimed compiled code.

Inputs: exactly the original telescope A,γL,γR,E,W,F,N,B above. Output ∃δ>0, a native smooth partial chart

```
Phi : OpenPartialHomeomorph Four X
ContMDiffOn (𝓘(ℝ,Four)) JFour ∞ Phi Phi.source
ContMDiffOn JFour (𝓘(ℝ,Four)) ∞ Phi.symm Phi.target
```

plus a produced smooth sphere room Γ with the explicit gammaStrip formula, and the canonical original native field ν from `actualLowerWhitneyRepresentativeTarget_holds`, satisfying:

1. `![1/2,0,0,0]∈Phi.source`, `Phi ![1/2,0,0,0]=A.arcs.leftExtension(1/2)`, and every q with |q0−1/2|<δ and |q1|,|q2|,|q3|<δ is in Phi.source. Phi.target⊆O; all inverse identities are real chart identities.
2. For EVERY q∈Phi.source, produce the original normal-ball membership and exact equation
   `Phi q=(T(⟨a.val+q2 • P.normal(q0)+q3 • normalQuarterTurn(P.normal(q0)),proof⟩, Γ(q0,q1))).val`.
   Retain `(q0,q1)∈Γ.source` and Γ equals the explicit normalized strip there.
3. For |t−1/2|<δ, |σ|<δ, the source `lowerRibbonSource(σ,t)` is in `interior B.K` AND the existing lower-middle open patch, and
   `Phi ![t,0,σ,0]=B.beta(planeCoordinates.symm(lowerRibbonSource(σ,t)))`.
   This exact pointwise equality and the original source are mandatory outputs.
4. For every q∈Phi.source,
   `Phi q∈Set.range(normalSlice O T a) ↔ q2=0 ∧ q3=0`.
   For small (t,v), `Phi ![t,v,0,0]=normalSlice O T a (Γ(t,v))`.
   Thus the ORIGINAL entire lower sheet has exactly the actual coordinate plane, not merely matching tangent spaces.
5. On the actual lower arc, `Γ(t,0)=γL t`. Produce `CanonicalSourceNormal γL ν` using the existing producer, and prove the ACTUAL derivative
   `mfderiv planeModel 𝓘(ℝ,E2) Γ (t,0) (0,1)=ν t`
   (with the basepoint equality casts made explicit), so Phi's v-column equals the true `lowerNativeLift O T a γL ν t` after native tangent transport. This pins the prescribed normal direction along the WHOLE small interval, not just at its center.
6. For small t,σ with 0≤σ<δ, `lowerRibbonSource(σ,t)∈lens`, and with 0<σ<δ it is in `interior lens`. The original lower boundary is σ=0. Shrink δ using `edgeScale>0` and the polynomial roof, rather than assuming a source half-space comparison.

All fixed δ bounds, chart domains, original equality-to-baseline and derivative invertibility are OUTPUTS. Inputs need no ready chart, no normal-zero integer, no desired framing change, no simply connected complement, and no new global geometry. `RichBoundaryGeometry W` need not be a successful additional input because the actual middle formula gives the specific geometry directly.

## 4. Exact reusable native inverse suppliers and dependencies

- `ActualTransverseSphereCornerChart.exists_smooth_ift_chart`, C3 `actual_transverse_sphere_corner_chart/ActualTransverseCornerChart.lean:22`: ordinary smooth inverse theorem on an actual open domain, with BOTH maps smooth on their entire resulting source/target. Reuse by transporting a native sphere chart and explicit Φ into ordinary coordinates.
- `normalProductChart`, same file:65, is the ACTUAL boundaryless normal-product chart. `exists_normal_product_ift_chart` at:80 outputs native coordinate charts on that product. It does not impose boundarylessness on ambient X.
- DG `SphereSeparation.exists_nhds_isOpenEmbedding_domRestrict_of_contMDiffAt_of_bijective_mfderiv`, ManifoldInverseFunction.lean:12, applies only to boundaryless source/target models. It can be used for the sphere strip, but alone supplies no smooth inverse; use the full smooth inverse theorem above for the accepted room.
- `ribbon_sources_smooth`/`ribbon_sources_rank`, RibbonSourceCoordinates.lean:69,99; exact `lowerRibbonSource(σ,t)=(t,edgeScale(t)*σ)`, with `edge_scale_pos`.
- Existing `CanonicalSourceNormal` fixes the ambient sphere-cross formula; `lower_native_lift_whole_tube` gives exact conversion to original whole-tube derivative. Reuse instead of inventing another coorientation.

The finite-step proof DAG is: SAME gamma smooth/rank -> canonical gammaStrip smooth and two-column derivative -> native sphere partial diffeomorphism -> original varying-normal product partial diffeomorphism -> exact original beta/sheet/native-vector/source-side consumer. The first genuine missing geometric leaf is the sphere strip with actual canonical derivative and smooth local inverse. The preceding baseline equality is already derivable from retained open identities and is not the bottleneck.

## 5. Immediate consumer after the room; honest remaining insertion leaves

C2's sealed completePatch `1c635c00209ac0c04835e61b81e70a24ffe9a871` is written in the SAME coordinate order `(u,sheetTransverse,diskInward,normalComplement)`. Choose small positive affine scalings so the entire compact model image fits inside Phi.source and the source rectangle fits inside the actual lens collar. On its baseline, the mapping is exactly the equation in §3.3. Native smooth/rank follows by composition with Phi; sheet incidence is transported using §3.4. C2's open side/top equalities then give actual gluing germs, not just boundary values.

**Not part of this first room milestone:** choosing the finite fitting scales; global map pasting outside the source rectangle; ensuring the new compact image avoids the original outside disk and other protected sheets; proving the exact updated global intersection ledger; constructing a NEW whole collar; relating its full canonical `actualFrontierLift` to the old one; full relative degree/excision/framing change. In particular, compactness + `B.boundary_clean` helps isolate the original disk at the chosen boundary point, but a completed globally separated insertion must actually prove and consume that isolation, not assume it from the local chart. The raw TubeArcData only records the named two sheets; do not invent a family of other protected sheets or its avoidance.

This task is independent of C1's local-index theorem and does not duplicate C2's finite map, rank, injectivity, cutoff or quotient calculation. No original Poincare completion is inferred.

## 6. Source correspondence / acceptance

This is the actual local chart needed to insert the classical boundary twist (Schneiderman, *Introduction to Whitney Towers*, §2.2, Fig.28, pp.25–26). The explicit sphere-strip/product construction is our implementation, not a quoted published formula. Freedman1982 printedp437 specifies the particular extendible Whitney boundary section; that is why the canonical v-column and original corners remain mandatory downstream.

Freeze the original native target, compile official4.35, preserve all failures/snapshots, run exact raw original consumer and all-owned std3/safety including private/generated declarations. A room proof is accepted only with actual smooth inverse and the same original beta/sheet parameter equations. No sorry/admit/sorryAx/new axioms/unsafe/partial/implementedBy; no global model-boundary shortcut.
