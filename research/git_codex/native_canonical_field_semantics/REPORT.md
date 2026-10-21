# Independent semantic review: canonical native cancellation-field infrastructure

Verdict: **PASS, LIMITED ASSEMBLED INFRASTRUCTURE SEMANTICS**. No concrete semantic defect was found in the reviewed statements and proofs. This is acceptance of the actual same-field construction, its smoothness/support/end-preservation/pullback infrastructure, and the original-good-pair producer of the full constants and actual middle parameters. It is **not** acceptance of full-field nonvanishing, a cancellation theorem, or the original project theorem.

Original Freedman four-dimensional **topological** Poincare goal: **NOT_COMPLETE**. Human expert review: **NOT_REVIEWED**.

## Scope and independence

The reviewer did not author the mathematical sources. Review was restricted to the parent-supplied candidate identity `cebbcf0c6b8b966c4d7d50a04f639b2bd56c3724`, the named suppliers needed to interpret its statements, and the explicitly authorized constructor supplement `1aaf42f24232708164e01a07eb1ece90f2198cb0`. These identities are parent-supplied provenance; no Git-to-blob verification is claimed.

The three principal new sources read in full were:

- `native_cancel_field_assembly/source/NativeCancelFieldAssembly.lean`, receipt source identity `1aa6c5c372df15c9f316bc52a10dc5f39817aa3170d217cefbc890df585f71d0`.
- `native_canonical_cancel_consts/source/NativeCanonicalCancelConsts.lean`, `16f428d12f4d127bed2f729f9eee474f9c243450f8910000e0ad91cc2c4352d5`.
- `native_canonical_cancel_consts/source/NativeCanonicalMiddleParameters.lean`, `0927e8a229e4bc7c9b5b93e3177716d878463917f5764ca73356a699b0004234`.

The supplement is `native_cancel_outside_spec/source/NativeCancelOutsideTarget.lean`, receipt source identity `cb766fbc35b926280dec8204b4d5b94d49e93fa9eb614f88f2fa88073ca2b830`. Only its proved/defined canonical constructor is included in this PASS. Its `nativeCancelOutsideTarget` is an **OPEN proposition definition**, not a theorem or assumption discharged by this review.

I read `integration/AGENTS.md`, `docs/GOAL_AND_RULES.md`, and `docs/COLLABORATION.md`, including their latest supplements. No Lean process, rebuild, all-library or object hash census, old-bank recompilation, Git/state operation, UI operation, new model, or ordinary-module extra audit was performed. Only this review's `REPORT.md` and `RESULT.json` were written.

## Literal field and original data

`NativeCancelFieldAssembly.Parameters` (lines 28–44) contains only actual `NativeMiddleField.Parameters D F hq`, raw epsilon/tau/unit axis and the original smoothness, chart-index, radius/gap and width facts. It has no desired field, extension, support, pullback or nonzero certificate.

The definitions at lines 54–77 retain the actual `D : GradientLikeStrip fiveModel g a b {p,q}` and `F : RelativeGradientFlow D` on `CappedCylinder (U : Set P)`. The local manifold instance explicitly translates `nativeModel` through the existing `fiveCoordinates`; there is no global `Boundaryless` premise. The field is literally

`D.V + (D.chart p hp).push pModel + (D.chart q hq).push qModel + middle.localizedMiddle`.

The p/q bump formulas use the reference choices `mprime = 3/rp + 3/rq + 1`, `epsilon_i = (r_i^2/2+epsilon)/2`, the same min/2 eta, and the sqrt straddling annuli. The q model uses the original `(D.chart q hq).hk` and its `hkq` proof. No replacement chart, vector field or flow is chosen.

I read the actual `NativeMiddleField` definitions and pasting proof (lines 30–77, 185–272), not only its report. The middle term uses the reference cut/plateau coefficients and actual `nativeTransverseField F hq c2 nu`; its localization is the indicator of the actual oriented tube. The transverse definitions (target lines 27–66) use the original `F.pi` and `F.flow`; the transverse field is the manifold derivative at zero of the explicit level deformation. The relevant actual supplier smoothness proof uses native interiority (supplier lines 77–91 and 399–407), not a boundaryless substitution.

`NativeCancelPushTarget_proof` is actually called at assembly lines 97–101. Its concrete source proves smooth push sections from the actual compact model supports and chart push API, proves the old-field equality outside their images, and proves physical-end vanishing through `CappedBoundary.boundary_eq_ends` (supplier lines 173–190). The middle supplier similarly excludes the physical bottom/top through its actual closed flow tube and native interiority. Assembly lines 116–120 therefore preserve `D.V` on the physical ends, not on a newly selected boundary.

## Smoothness, support and pullbacks

Assembly `contMDiff_field` (103–106) adds the actual base section to the actual globally pasted middle section. There is no properness or compact-height-slab input to smoothness, outside equality, physical-end equality, carrier interiority, carrier closedness, or the support inclusions.

The support contract is correct:

- `support (fun x => field x - D.V x)` and its closure lie in the union of the actual p image, actual q image and actual middle closed flow tube (131–137).
- `support field` lies in `tsupport D.V` union that carrier (139–145).
- The compact slab of the **original g** is required only by `isCompact_carrier` and `isCompact_tsupport_field` (147–156). Compact support of the old `D.V` is the existing `D.compact` datum.

In particular, the false stronger claim `support field` lies in the perturbation carrier alone is neither assumed nor proved.

Both pullback proofs (169–232) apply the same literal inverse-chart manifold derivative to the same `field`. They use `D.model`, the actual chart `pullback_push`, and the disjointness of the original two chart images to kill only the opposite push. On the actual oriented-tube branch they expand the actual middle term and map sums/scalars through the continuous linear derivative. `pChartZ` and `qChartZ` (79–84) are exactly that inverse-chart derivative applied to the actual native transverse field. There is no substitution of a coordinate vector for a tangent vector.

The q formula retains `ModelField.modelField (D.chart q hq).k`; it does not accidentally replace q's index by zero. The squared-radius variants (234–263) derive the needed model-radius domain from the original `8*epsilon < rm^2` bound. These are actual formulas for the same field, not implications from a desired pullback assumption.

This agrees with the relevant reference definitions and proof shapes in `stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/CancelField.lean`: inverse-frame transverse fields 1027–1031; full constants 1073–1089; middle/push/field definitions 1101–1126; actual support carrier and support of the full field 1354–1395; pullbacks 1431–1482. The reference's nonzero branch begins separately at 1603 and is outside this PASS.

## Canonical full constants and real parameter producer

`exists_canonical_full_cancel_consts` (39–69) has only the original native context, original smooth g, positive epsilon, `F.nativeGoodPairAt`, quantitative chart inequalities and critical-value gap. It internally calls `exists_canonical_buffer_cone`. No external `AxisData`, successful arm/entry/orientation, hdB, hcone or regular-domain certificate is an input.

I read the actual canonical buffer cone constructor. Its axis data, entry point, chart indices and arm are produced by `exists_native_buffer_level_entry` from the same good pair; its p annulus is the actual sqrt straddling annulus, not DS184's intermediate third-radius buffers. Its axis is the normalized actual entry vector; its sign is selected from the actual arm index, and positivity of the signed negative q coordinate is proved internally. The raw DS184 numeric/domain theorem is actually proved from the original strip and flow; in particular its `tube_flow_domain` is obtained from original height avoidance, not passed in as an assumption.

The new specialization derives each premise of Claude's `nativeFullCancelConstsTarget_holds`: `2*gamma < 3*epsilon`, `3*epsilon < rm_p^2`, the strict lower level, whole-window regular-domain containment, and the two upper-level bounds. Rewriting `C.lo_eq`, `C.hi_eq`, `C.nu_eq` aligns its whole window with DS184's actual closed window. Signs and flow times retain the original downward-flow convention.

I read Claude's actual full-constants target and proof. The target retains an explicit `[T2Space P]` binder. Its record's hdB is the whole oriented p-ball estimate with the actual p-frame transverse derivative; its normalized hcone has the reference strict domain. The proof calls the actual hdB producer with the same `B`/entry/axis/orientation, selects `deltaPrime = min(delta0/2, sqrt(epsilon)/2)`, calls the actual normalized cone producer, and restricts hdB to deltaPrime. Neither desired estimate is an input. The normalized cone supplier's signature and scalar comparison preserve the strict normalized condition; no full-field nonzero assertion enters this chain.

`middleParameters` (36–68) fills every actual middle record obligation, with literal `nu`, eta, c1/c2, delta/deltaPrime, sign and `lam = 1/(nu-eta)+1`. The width deduction is valid: `deltaPrime^2 < epsilon`, `nu < epsilon` and `8*epsilon < rm_q^2` imply `2*deltaPrime^2 + 2*nu < rm_q^2`. The terminal `exists_canonical_full_cancel_parameters` (102–117) produces C and M internally from the same original inputs. It does not ask the caller to supply C. The values theorem is reflexive, and the eta-right estimate proves `nu-eta > 0`; the lambda bound and positivity follow.

The supplement's `canonicalFieldParameters` (31–53) supplies the remaining assembly fields from that C: the same middle parameters, tau, axis, hkp, delta width and tau/unit facts, together with the original hg/epsilon/radius/gap inputs. Its existing audit checks the literal expanded same-field equality by `rfl`. Thus the existing original-input producer followed by this constructor supplies an actual field with no new major mathematical premise. A separately named end-to-end existence theorem composed from these functions was not present among the reviewed statements and is not claimed to have been compiled in this review.

## Reused kernel evidence and precise limit

I inspected the actual successful author receipt JSON, audited-source code and count markers. The current three principal sources, both new audits, the supplement and its audit match their selected saved compiler snapshots byte-for-byte. All selected receipts below have actual `exit_code = 0` and use the pinned official Lean 4.35.0 executable:

- Assembly main005 and Audit002: all **73** owned public/private/generated declarations; std3 transitive axioms; no owned axiom/unsafe/partial/implementedBy; typed same-field/smooth/support/compact consumers.
- Canonical constants main001, middle parameters main002 and Audit001: **19 + 28 = 47** owned declarations, same std3/safety gate and printed exact terminal producer types.
- Constructor supplement main005 and Audit002: **13** owned declarations, same std3/safety gate and typed constructor plus reflexive same-field check.

The assembly's two unused ambient T2 linter warnings are preserved and do not add a mathematical premise beyond the declared Hausdorff context. I also inspected the targeted existing successful supplier receipts for raw middle007, canonical buffer cone005 and Claude full-constants target001/proof001. This review reuses those receipts and the supplied dependency provenance; it does not claim an independent old-library compilation or a fresh census.

There is no circular producer or vacuous desired-result implication in the reviewed chain. The remaining original good-pair, smoothness, chart-radius/gap and optional compact-slab premises remain explicit. **Outside-region nonzero, p/q/middle full-field nonzero, a new cancellation function or flow, 0/1 cancellation, Whitney disks, disk embedding/DET, a global product, Casson standardness and the original Freedman theorem remain OPEN / NOT_COMPLETE.**
