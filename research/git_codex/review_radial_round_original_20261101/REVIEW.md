# Independent grouped review: TOP radial gauge and original whole-round cut

Verdict: **PASS_WITH_SCOPE**, with the existing-provider provenance limits described below. No concrete mathematical, type, radius, witness-preservation, environment-stage or source-binding defect was found in the seven fixed packets. This accepts genuine TOP radial shape correction and a whole round **image** with an explicit angular parameter homeomorphism. It does not remove that angular homeomorphism or prove the original theorem.

Task `CX-REVIEW-RADIAL-ROUND-ORIGINAL-20261101`; reviewer `/root/review_unit_whole_cut_20261031`, independent of these proof authors. Resume/task registration: integration `cac6f863587d45a829f3634b697edb40efb49d03`. Fixed source integration: `5b4f835ca60c2be44191cabb4c27d50bf88c00e8`. Latest original source: `860790eba8a5d2d36655546285887ad9aa7a10e3`. I used the immutable `20261101-frozen/EVIDENCE.json` and `FINAL62_SOURCE_RECEIPT_INDEX.json` as the per-packet and per-module indices. Earlier 28/10/13 scoped acceptances are inherited; their modules are not recounted as new semantic coverage.

| New packet | Fixed proof | New modules | Actual owned / generated | Actual proof closure |
|---|---|---:|---:|---:|
| Parametric radial shell | `4c99a5802faa75e013f6bdba7822e52c2ed4914e` | 5 | 61 / 17 | 16027 |
| Compact-chart TOP extension | `e733bf34bd10e39d10908bd593d1f69a78c1bb0c` | 4 | 47 / 4 | 3043 |
| Actual marked radial parameters | `6a026ba697933fe01ca91fd81cd5f221c8525b01` | 6 | 47 / 6 | 31455 |
| Conditional Gamma-coordinate ambient bridge | `c97f5fa390fce2346ab05b7e8cddf7d6f5901e8b` | 4 | 33 / 19 | 29414 |
| Actual SAME-Dov radial gauge | `adbef417e49bf542f989f460b4b4510dcacb3d1c` | 10 | 111 / 14 | geometry31282; coordinate31614; physical31893 |
| Protected round whole cut | `d3796a91c2c4a64740862c49aca59f720e49c80f` | 5 | 57 / 8 | 32515 |
| Original-only round whole cut | `860790eba8a5d2d36655546285887ad9aa7a10e3` | 5 | 28 / 8 | 100523 |

The 39 new final modules have 384 owned declarations, private0 and generated76 across nonoverlapping gates, all standard-three only. Closure sizes are per actual root, not disjoint counts to be added. Detailed fixed raw commits, source/receipt/object bindings and individual gate coverage are in this review's `EVIDENCE.json`.

## 1. Actual parametric plane shell and its inverse

`RadialShellTarget` asks for an actual plane homeomorphism family for arbitrary topological parameter space B, including empty B. Its inputs are joint continuous positive direction-dependent scale k, uniform bounds m/M and the strict numeric room `r0 * max 1 M < R`; a successful homeomorphism or inverse is not an input.

`RadialDirectionCore` lifts the real positive radial collar to the complex plane without rotating rays. Direction is only asserted continuous away from zero. The inverse is explicitly the same lift with the two marked radii swapped. The proof uses positivity of nonzero output radius to recover the same direction before applying the real inverse identities; it handles zero separately. This is a genuine two-sided inverse, not merely radial monotonicity without a supplied inverse.

`RadialShellContinuous:12–49` proves joint continuity at normal zero by a uniform inner radius and slope estimate, then squeezes the output norm to zero. Away from zero it uses actual direction continuity and the real collar's joint continuity. For the inverse, Main uses its own uniform inner radius `r0*m > 0` and slope bound `1/m`. The real supplier's two seam equalities and continuous piecewise gluing at a and R were inspected; the new shell formula includes the inner seam by the actual equality, not by extending an open-shell formula without justification.

Both directions are literally identity for norm at least R. Closed-ball invariance follows from injectivity and that outside identity, in both directions. The k=1 case is the actual identity homeomorphism. No normal-origin smoothness, angular rotation, frame homotopy or nullhomotopy is claimed. The two legacy real-collar providers have the evidence limitation recorded in section 8; their current mathematical sources and successful source-hash receipts were read.

## 2. Pure TOP partial-chart extension

`CompactChartTopTarget` is genuinely topological: arbitrary topological E/X/P, T2 ambient X, an open partial homeomorphism, joint forward/inverse coordinate continuity, compact K in its source, and forward fixation off K. It has no manifold, normed-space or successful extension/MapsTo premise.

Core derives inverse fixation off K and constructs the actual source-subtype homeomorphism family with forward/inverse joint continuity. Main derives source and K preservation from injectivity and fixation, then uses `exists_homeomorph_extension_family_of_isOpenEmbedding`. I inspected that existing TOP supplier: joint continuity on the open image comes from conjugation, and off the image it is locally identity in the complement of the closed compact image j(K); the inverse is treated with the same actual family and inverse laws. This is not the infinity-smooth extension theorem under a weaker advertised name.

The returned global family is on the same X. Its formulas are the literal extend-by-identity chart conjugations in both directions, including outside the chart target. Parameter identity, fixed coordinates and inverse fixed coordinates are proved. The common compact support **bound** is the literal e(K); no equality with the minimal moved-point support is asserted. The actual owned gate explicitly excludes the smooth family supplier from the TOP producer's proof closure.

## 3. Real base bump, actual norm bounds, and phase continuity

`SameGMarkedGaugeGeometry:27–48` constructs a genuine compact continuous bump equal to one on the original unit circle, with support inside the actual marked base minus {0}. Thus the bump is identically zero on a neighbourhood of the base phase singularity, rather than just taking value zero at that one point.

The same file derives positive lower and finite upper bounds for `norm(A(theta) u)` on every original theta and every unit direction u. The lower bound uses the previously accepted actual inverse norm bound and the real inverse law, giving `1/N`; it is not an assumed nondegeneracy bound. The upper bound uses the actual operator norm. The actual joint normal-norm function is continuous.

`markedGaugeScale` is exactly `1 + clippedTime(t)*bump(z)*(norm(A(direction z)u)-1)`. Clipped time is globally continuous, lies in [0,1], and is t on that interval. The scalar convex estimate supplies positive lower `min 1 m` and upper `max 1 M` uniformly. `MaskedPhaseScaleContinuity` handles base z=0 by eventual equality to the constant one, using the actual locally-zero bump. It does not claim that direction extends continuously to zero. Off zero it composes the ordinary continuous ingredients. The final parameter producer internally supplies the base and actual bounds; no successful scale or numerical estimate remains as a new original input.

## 4. Actual coordinate gauge and two environment stages

The root constructs `productGauge` from the actual plane family, preserving the base coordinate and using the real plane inverse. It proves both joint continuities, initial identity, zero-axis fixation and outside-support identity.

`SameGMarkedCoordinateCore` sets `Rout = child.radius/2` and `sigma = Rout/(2*upper)`. All positivity, strict room and old marked-domain inequalities are proved. The compact coordinate support is the actual product `tsupport bump × closedBall 0 Rout`, contained in the old marked domain. Tracking on the complete closed sigma disk uses the shell's actual inner formula. Normal v=0 is handled explicitly before division; nonzero v uses real linearity to identify the directional norm. Both original and image parameters stay in the real marked domain, using the actual shell's closed-Rout-disk invariance.

The apparent environment transition is legitimate. Receipt timestamps identify early hash `88d65e8a3deca0da44130ddd5d0d3c54ed50821ee5a0a9777838752992e4696d` and later hash `37bd3fdb00f4fb50ef9e57c9a98541c5e17cb0f33d0a5e178a071cfd05b572af`; the manifest's hash list itself is not a chronological assertion. The later environment only adds the new parameters and ambient object prefixes. All previous prefixes retain their order and other environment data are unchanged. I checked their objects for replacement and every one of the 39 modules' direct imports in its archived versus current environment: effective bytes agree. Early successful source/log/object receipts remain bound to their archived early environment; they were not falsely reported as compiled under the later environment.

## 5. Literal Gamma chart and complete relative protection

The ambient packet is honestly a conditional factory accepting `MarkedCoordinateRadialGauge Dov`. The root's final `sameGMarkedRadialGaugeTarget_holds` explicitly supplies that coordinate producer. The final statement is therefore an actual SAME-Dov gauge, not the conditional factory alone advertised as complete.

`gammaChart` is the exact fixed beta translation followed by the same c, forgetting only its smooth decoration. Its map equals `markedBoundaryPhysical c beta`. Its true source contains the whole old marked domain. Compact coordinate support is mapped through that chart into the same protected marked physical region and U.

The crucial cap proof uses `whole_cap_recognition` **in these Gamma coordinates**: if Gamma(p)=cap(x) with x in the entire original disk and p in the real marked domain, it proves p=(x,0). It does not reuse the earlier unrelated G-chart zero recognition. Inside the compact image, actual coordinate zero fixation and the TOP extension's exact conjugation fix the cap point in both directions; outside it, the extension is identity. The entire selected g(C) is disjoint from this support by real `whole_product_clear`, and is fixed forward/inverse for every real time. No compact/closed g-image or hfree success input is added here. The audit expressly rejects the old G-chart recognition and the infinity-smooth extension supplier from this bridge's actual closure.

The physical sigma equals the supplied coordinate sigma definitionally. Tracking is on the full closed sigma disk for t in [0,1], and includes normal zero. Joint continuity, support, and cap/g protection hold for all real times. The resulting family is TOP; smoothness at the normal zero is not asserted or needed.

## 6. Actual whole-round model and explicit angular residual

The combined family is exactly `W.J_t ∘ B.H_t`. Forward and inverse joint continuity follow in the correct composition orders. The union B.support ∪ W.support is a common compact bound in the same U, both maps are identity off it, and both cap and selected g(C) are pointwise fixed in both directions for all real times. The original whole-model map stays a closed embedding and stays in U at every real time; it starts at the original realized map. These claims concern the entire finite model, not only its outer boundary.

The new factory requests actual inverse-normal disk control at **W.sigma**, calls the genuine old parent cut supply below `min(rmax,K.radius)`, and retains that returned Rc and all parent data. Hence the complete disk of actual radius **rCut/2** maps under A(theta).inverse into W's tracking core. No old radius is renamed small, and no old tube-radius disk parameter is reused as if it had this new radius.

The old exact anisotropic endpoint is then followed by W's real radial tracking. The explicit zero branch in `normal_inverse_radial` handles w=0. The resulting pointwise equation is precisely

```
combined_1(realized outer(theta,w))
  = Gamma(theta, radialRound(A_actual(theta).inverse, w)).
```

The root obtains the pure existing rounding disk family at the actual radius rCut/2, constructs its **inverse** as a base-preserving parameter homeomorphism, and proves its second component is the displayed radialRound inverse. Surjectivity of that homeomorphism proves the whole outer range equals the range of `markedBoundaryClosedMap c beta rCut`. This is the full closed normal disk, including its centre and rim, with the original base conjugation/chi/signs retained through the parent data.

This proves a round outer **setwise image with explicit angular marking**. It does not prove the pointwise equation Gamma(theta,w). The residual angular family radialRound(A_actual^-1) is neither dropped nor contracted. Nothing here proves specified Whitney framing zero or a fully prescribed relatively standard block. The newly active root task after this checkpoint is outside this review.

## 7. Entire original ledger and prior callback retained

An independent full-body comparison confirms that `OriginalProtectedRoundMarkedWholeCutReady` has exactly the old complete Ready body after the normalized-predicate replacement and whitespace normalization. In the normalized predicate, all prior prefix data and the final old hwhole callback are retained, and the overlap callback keeps its **entire** old B-specific per-caller parent supply as data before appending the new W-specific callback.

The original Core extracts the actual same Dov/hJ/B/hParent; it passes hParent to the actual round target and returns hParent unchanged along with a single W valid for every positive caller bound. Original P enumeration and signs still come from the pre-normalized G; cuts are on the retained normalized G'. No old B, annular J, Dov, epsilon/N/Z/G-prime, F/g/cap/d0/a, U or nested old witness is replaced.

The final Consumer supplies the real root target, whose root supplies the actual gauge and generic bridges. The final original Pair has only T/hT/w inputs, with the full original immersion witness. The conditional `_of_round` functions are intermediates, not falsely unconditional final suppliers. Strong forget returns the immediate previous original marked whole-cut Ready/Pair with the same selected Dov/J/B and **the entire old hParent**, not a weaker historical projection.

## 8. Independent evidence, gates and provenance limits

Read all 39 assigned sources, including all ten audit modules, plus the decisive real-collar and TOP library supplier bodies. Independently validated against both checkpoint indices:

- Current sources equal the fixed per-packet Git bytes, each successful before/after source hash and archived source snapshot. All frozen raw target bytes are unchanged.
- All 39 indexed final receipts have actual/raw exit zero, no timeout/watchdog/error and zero warning/error/sorryAx diagnostics. Receipt, log, archive environment, wrapper and effective object hashes agree. Every direct import resolves to equal archived/current object bytes.
- All ten gates have disjoint owned module coverage whose union is exactly these 39 sources. The real gates cover 384 declarations/private0/generated76. Source inspections verify rejection of owned axioms/unsafe/partial/implementedBy replacement, standard-three-only axiom collection, exact raw types, and real value-plus-type supplier-closure traversal. The raw-only round gate covers its complementary target/own audit declarations; its actual proof gate supplies both exact raws and closure checks. Counts are not double-counted.
- All 42 direct provider-binding rows validate within their stated provenance class. The actual original closure has 100523 constants and includes the genuine radial gauge, actual inverse control, pure rounding family, range argument and previous original pair. Its 12 required suppliers and four literal raw outputs are present.

There are five explicit existing-provider limits, not hidden modern-build claims:

1. The two older real-collar receipts record source hashes and successful compilation, but lack archived source snapshots and object hashes. The current matching sources were read, legacy receipt hashes checked, and current first-effective objects independently pinned. This does not retroactively create a modern source/object binding.
2. The two differential-geometry TOP/extension library dependencies are fixed library Git sources with pinned existing Lake-cache objects and traces; they were not freshly source-bound compiled for this review.
3. The Urysohn provider is an inherited pinned mathlib cache, likewise not a new source-bound build.

All remaining checked provider rows use modern source-snapshot/success/object receipts. These limits are preserved in `EVIDENCE.json`. No whole-library rebuild, repeated old-baseline gate, author verifier that rewrites manifests, or new Lean compile was needed because no concrete unresolved proof or binding defect remained. Existing official Lean4.35 guards stay 240 seconds / 8 GiB / 8,000,000 heartbeats, with explicit aliases unchanged.

Binding digest for the 39 independently checked module rows: `a6887d445b8635d8f8a3d5c86dff133f683854d48f347736c402a983cefe9fac`.

## Remaining boundary and handoff

Accepted: actual supported TOP radial shape correction, whole-model transport with same U and relative protection, whole round outer image at the genuine selected cut radius, and original-only assembly preserving the complete prior ledger. Still unproved by these packets: pointwise plain prescribed marking, angular/framing cancellation or valid prescribed-framing repair, fully prescribed relative standard-block recognition, relevant signed/Euler/push-off accounting, embedded Whitney/DET, infinite Casson standardness/controlled shrinking, actual handle cancellation, same-W proper product, smoothing, and the full original Poincare theorem. No theorem-progress percentage follows from these module counts.

This bounded review is complete and its exclusive scope is released. Only this REVIEW.md, REVIEW.json and scoped EVIDENCE.json were written; no proof source, integration state, immutable checkpoint, task queue, account setting or other author's file was changed. No commits or new authors were started. Root owns host commit and integration.
