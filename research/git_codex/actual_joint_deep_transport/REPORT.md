# Actual original-F upper transport fixing a genuine original deep sublevel

This package proves `Poincare4D.ActualJointDeepTransport.exists_actual_joint_upper_transport_fixing_deep`. Its input is precisely the same original F/regular-endpoints/critical-value/tolerance/smooth-g/compact-g-sublevels/two-baseline contract as the previously compiled actual upper-transport theorem, plus the existing P smooth-manifold and Hausdorff instances. No cutoff support, relative-fixing, field, flow, chosen A, suspension or homeomorphism certificate is a caller input.

The output internally constructs positive ρ≤η, original `A : JointRoundings F c ρ`, actual `S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200)`, and the actual ambient map `E = S.endpointHomeomorph`, and proves:

- E and its inverse fix every original point with `g x ≤ c-A.b` **pointwise**;
- `g (E x) ≤ c+A.b/4 ↔ normalizedFamily A (x,0) ≤ 0` on all the original W;
- E and its inverse each preserve both original end ranges separately;
- the literal initial normalized-sublevel/original-upper-sublevel homeomorphism, its forward and inverse underlying point formulas, and both end-range membership equivalences.

This is a **new relative choice** of the actual cutoff, on the same A. It does not incorrectly assert that an arbitrary earlier choice of S or E was already deep-fixing.

## Two indispensable source-level corrections

1. The earlier general constructor chose its compact cutoff χ in `univ`. Therefore K being disjoint from a deep set alone does not imply that the projection of `tsupport χ` is disjoint from it. `RelativeGeneralSuspension.lean` actually chooses χ subordinate to a proved admissible open set O and retains `tsupport χ ⊆ O`; the original time cutoff and genuine native suspension proof are otherwise retained. No old author source is modified.
2. The actual smooth rounding correction is not assumed nonpositive. The source `smoothCap_ge_sub_two_mul_eps` gives the genuine possible positive error δ/2, and the actual ratios are **δ=b/20**, ε=b/4. The proof uses this real error, rather than the unsupported identity `jointFunction(0)≤g`.

## Actual quantitative proof

`ActualJointHeightBound.lean` proves directly from the existing smoothCap inequality that the model attached function is at most `normal+ε+δ/2`. A convex-combination calculation using actual smoothTransition values in [0,1] gives this bound for both the spatial rounded model and the actual linear-inward-coordinate end rounded model. Pullback to the original whole closed box retains the original baseline value.

`ActualCorrectionHeightBound.lean` proves the actual original Morse rounding's δ/2 bound, including the original outside-chart branch. For each original bottom/top correction, it retains the real core membership branch and original box/value identities. Each individual original correction at parameter zero is therefore at most **b/40**. Pairwise disjoint original kernels mean at any spatial point the actual joint sum is either the unmodified baseline or the one selected original correction. This proves:

```lean
jointFunction A (x,0) ≤ g x + A.b/40
normalizedFamily A (x,s) ≤ g x - c + 11*A.b/40 -- s∈[0,1]
```

The second bound uses the already-proved actual parameter affinity, not an invented replacement H. If a point belongs to the actual thin joint strip `|H|≤2*(b/200)` with parameter in [0,1], the lower absolute-value estimate and the above upper bound prove **c-b < g x**.

`ActualDeepSuspension.lean` chooses the genuine cutoff in the open set
`O = {z : W×R | c-b < g z.1}`. Openness follows from actual smooth-g continuity; the thin strip containment was just proved. Hence every point of the actual active projection has g>c-b. For g≤c-b, the existing proved off-active spatial stationarity gives the actual forward/inverse ambient endpoint pointwise equalities. Parameter stationarity is neither needed nor asserted.

`ActualDeepUpperTransport.lean` constructs A/H/K/V directly from `exists_actual_spatial_family_field`, constructs this relative S internally, and reuses the already-proved general endpoint dynamics and arbitrary-H sign transport. It retains the same literal normalized H, original g, physical ends and underlying restriction values. It does not repeat the ODE proof.

## Provenance and exact remaining boundary

The relative cutoff construction adapts the actual constructor frozen in `39473dcb0a9caabcc416fa978dd98cb584fa2866`; generic endpoint dynamics are reused from `861fc5054fdf9e7fb19b3ae4de736b736cf90253`. Actual parameter affinity is reused from `15c3d19d1e3584cbe7a01468492353031ab4a00a`. The final literal upper transport retains the same consumer shape as `198393cc4927b09df1f5c07f64f9c979880b96ab`, strengthening it with real relative fixing rather than assuming it. The actual spatial-family producer and all its original Codex/DeepSeek contributions remain imported with their earlier provenance.

Author: Codex subagent `/root/native_spatial_field_peer`. All new mathematical sources are confined to this package. No original author's source or compiled object directory is edited.

This proves the explicit original deep-cut relative property for the actual ambient transport. It does not prove pointwise fixing at c-b/4, identify the entire initial normalized sublevel with the finite attached-cell union, prove a full handle cancellation, proper product, Casson standardness, DET, smoothing, or the original Poincaré theorem. The retained original P smooth structure and original F are still upstream inputs. No completion percentage is altered here.

## Actual verification

Official Lean 4.35.0 compiled all five final mathematical sources and Audit with exit 0 and zero warnings. The all-owned gate checks **15 declarations**, including the private scalar blend helper and any generated declarations, and rejects owned axioms, unsafe/partial/implementedBy and nonstandard transitive axioms. Only propext, Classical.choice and Quot.sound occur. `build/Audit-001.log` contains the terminal type and principal explicit `#print axioms`. Final source hashes and exact successful receipts are in `VERIFICATION.json`; failed developmental attempts remain preserved and are not accepted builds.
