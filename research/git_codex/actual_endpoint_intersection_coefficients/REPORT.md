# Actual endpoint intersection coefficients

**SEALED PASS:** official Lean 4.35.0, actual `AuditEndpointIntersection-002`, **ALL70 / 5 mathematical modules**, including **0 private and 19 generated/internal declarations**. Both exact frozen raw target-with-parameters gates passed; zero warnings; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); no owned axiom/unsafe/partial/implementedBy declarations. Six accepted current owned build receipts, 56 named supplier bindings and 64 inherited selected pins verified. Six failed and six superseded successful attempts plus the signature diagnostic are preserved.


This packet proves the concrete local determinant-to-intersection bridge in the two frozen contracts `normalIntersectionFactorizationTarget` and `originalEndpointIntersectionTarget`. It retains the exact original A/E and selected γL/γR, actual native derivatives and actual ambient normal maps. The frozen target source was compiled before the proof and has not changed.

## Exact formulas

Write L,R for the ordered two-dimensional sheet derivatives; NT,NS for the true normal derivatives annihilating the first and second sheet respectively; P=(NT,NS), in that order. All matrices use the existing `ActualIntersectionSign` ordered Fin4 coordinates. `paired_joint_matrix` proves the literal matrix equality

```
P ∘ [L,R] = [[0, NT∘R], [NS∘L, 0]].
```

The swap of two two-dimensional blocks is even. `normalIntersectionFactorizationTarget_holds` proves

```
det(P ∘ [L,R]) = det(NT∘R) det(NS∘L),
det(P) det[L,R] = det(NT∘R) det(NS∘L).
```

It derives the four determinants' nonvanishing from injectivity of L, R, and the actual paired map, together with the two actual annihilation equalities. It then derives the computed sign identity using the **existing** `ActualIntersectionSign.localSign`, not a new arbitrary sign.

At t=0 or t=1, L is the actual first normalSlice derivative applied to the ordered native source pair `[γL′(t), canonicalNativeNormal γL t]`. R uses the corresponding SAME selected γR pair. The second sphere-cross normal is the same canonical construction as the first. Rank is required only on [0,1]. At the literal original meetings, `originalEndpointIntersectionTarget_holds` proves the basepoints equal before using normal annihilation and paired-normal injectivity. It derives every determinant's nonvanishing from `TubeArcData.transverse₀/₁` and the genuine source pair independence.

Use the actual computed values

```
p(t) = originalPairOrientation E t = det P,
r(t) = originalRightNormalDet E t = det(NT∘R),
j(t) = originalJointDet E t = det[L,R],
ε(t) = originalLocalCoefficient E t = existing localSign[L,R].
```

The NS∘L determinant is **exactly** the previously frozen forward `endpointDelta E t = δ(t)`, with the original sphere-cross normalization. Therefore, at the actual endpoints,

```
p(t) j(t) = r(t) δ(t),
ε(t) sign(p(t)) = sign(r(t)) sign(δ(t)),
ε(t) ∈ {1,−1}.
```

Both p and r remain computed nonzero factors. Define the integer conversion factor

```
κ(t) = endpointOrientationFactor E t = sign(p(t)) sign(r(t)).
```

`actual_endpoint_coefficient_conversion` proves `ε(t) κ(t) = sign(δ(t))`, and `endpointOrientationFactor_sq` proves κ(t)²=1. Neither p nor r nor κ is assigned the value +1.

## Concrete consumers

All names below are in `Poincare4D.ActualEndpointIntersectionCoefficients`; import `EndpointIntersectionConsumer` from this scope's objects bank.

- `expanded_normal_intersection_factorization` and `expanded_original_endpoint_intersection` expand the two frozen raw statements.
- `original_endpoint_intersection_coefficients A` internally consumes the existing original open-edge producer, retaining its SAME γL/γR, E and W and both all-real original arc identities. It supplies the actual endpoint meeting, determinant identities/nonvanishing, local coefficient ±1 and corrected coefficient identity.
- `same_whitney_corners_iff_corrected_intersection_coefficients W` proves
  `SingleSignPositiveCorners W ↔ (ε(0)κ(0))(ε(1)κ(1)) = −1`.
- `opposite_coefficients_endpoint_criterion E hpair`, for the visible actual computed condition `hpair : ε(0)ε(1)=−1`, proves
  `δ(0)δ(1)<0 ↔ κ(0)=κ(1)`.

This last equivalence exposes the exact local factor-coherence obligation needed when a real-sign pairing result has already supplied opposite actual coefficients. **κ(0)=κ(1) is not proved in this packet.** Identifying these computed coefficients with a globally coherent oriented/group-ring intersection system is also not proved.

`original_difference_derivative_det` additionally identifies the determinant of the existing coordinate difference operator on these actual native derivative maps with j(t), using the proved even-dimensional identity det[L,−R]=det[L,R].

## Native geometry and exact signature repair

The original derivative maps use the actual native tangent fibers and source sphere tangent vectors. They are not arbitrary independent matrices supplied to the endpoint consumer. The original meeting equalities justify use of the same ambient tangent model at the two sheets. `original_normal_annihilation` applies the proved literal ambient-normal kernel/slice-range identity at those same points. No global tangent-coordinate continuity is used in this pointwise result.

The first all-owned gate passed the standard-axiom/safety scan but correctly rejected an extra global `T2Space X` parameter in an initial proof assembled from older helpers. The frozen raw target itself did not retain that parameter. It was left unchanged. The final proof derives `T2Space O` from the actual tube diffeomorphism `T.toHomeomorph.t2Space`, recovers the same ribbon curve's smoothness locally, and derives the needed left rank/velocity identities without a global Hausdorff hypothesis. This closes the exact frozen raw signature; the failed gate and signature diagnostic remain preserved.

## Scope and provenance

Current owned source/object/log/receipt/snapshot/environment/wrapper bindings, exact raw-parameter checks and declaration counts are recorded in `VERIFICATION.json`. `SUPPLIER_PINS.json` records the named current endpoint38 and intersection103 suppliers plus inherited selected geometry. No library bank was rebuilt or rehashed. All earlier failed and superseded successful attempts remain in build/ with their snapshots. The inherited environment's descriptive `scope` metadata still names its parent; the executable builder uses its own resolved root, and every actual command/cwd/source/object plus selected-module binding is verified for this scope.

The historical paired-normal receipt011 and canonical-sphere receipt004 limitations remain explicit in the inherited pins: their earliest receipts lacked contemporaneous object hashes. Current selected bytes are pinned; later actual standard-axiom closure is checked without retroactively inventing those older bindings.

This is a local coefficient conversion theorem. It does not prove global ambient/sheet orientation coherence, group-ring coefficient identification or vanishing, κ equality across endpoints, a full Whitney-circle section, a framing obstruction calculation, an embedded framed disk, DET, or the full Freedman theorem. The local source text at Freedman printed p.437 remains the interpretation boundary for opposite-sign and framing claims. Independent peer review has not been performed by this author; human original-Freedman semantic certification is NOT_REVIEWED. No Git operation, new model/agent or foreign source write occurred.

## Exact accepted pins

- `EndpointIntersectionTarget`: source SHA256 `3d2e409ad27805cc1df1ce877f1bf35a3848eefedbb17acc96c4a87b4aa585c0`; receipt `EndpointIntersectionTarget-002.json` SHA256 `969a8a844968ea1ad6065118db3903aa607d1b3459a63838430616a03bc12874`.
- `NormalIntersectionAlgebra`: source SHA256 `44daff352a794bbe67035d9741db83a976bf3bf0220b0923e6cd0f9b48774107`; receipt `NormalIntersectionAlgebra-002.json` SHA256 `5c13e124350d293cb84f8fb7006efa62396bd01602f8b213c77aa6f437067170`.
- `OriginalEndpointIntersection`: source SHA256 `edaa59255dec307c88ffc195749469c39977b509f4e42ac5835d2fb593646db9`; receipt `OriginalEndpointIntersection-007.json` SHA256 `fab5b48ba79e40160d5f5fe1a0031ce4f784448bfd6061809dcc0e144bbeab31`.
- `EndpointOrientationFactors`: source SHA256 `f7c75cb8ccc2761c6601b29d662b614fa2d7e2f5f3555af12b622ff93091e214`; receipt `EndpointOrientationFactors-002.json` SHA256 `d14dbc3fc6772af3044bf15955c798e955f8abb8f0a168924b85e55b462f3251`.
- `EndpointIntersectionConsumer`: source SHA256 `bd62412f15e6ef8d7c27c6a62648b6c8a9e090a807349f9638609c7e726aeaba`; receipt `EndpointIntersectionConsumer-003.json` SHA256 `cf33c92d967a6e37c5d9c7d7fc466ba429df150e096d11680087af9f86993b71`.
- `AuditEndpointIntersection`: source SHA256 `9ff70fc73731caac534de92c7595e74eeed7e143c85027f7c554cb8d3614c290`; receipt `AuditEndpointIntersection-002.json` SHA256 `7607b11f3400c7402ee167acb5323256d0fd423036d9f23b15601d870246b561`.
