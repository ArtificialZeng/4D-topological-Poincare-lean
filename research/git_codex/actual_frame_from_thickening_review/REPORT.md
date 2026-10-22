# Independent scoped review: native frame and prescribed normalized packet

**Verdict: PASS for the stated conditional F/B/G producer.** No blocking mathematical defect was found in the eleven owned Lean sources at author commit `dda0b1ea4752974d2b2cb59d5df15b0faa9a2661` (integration import reported by root: `4696be6d`). This is a source-level mathematical review, not merely comparison with the earlier specification. The endpoint hypotheses remain real, explicit hypotheses. Their elimination by the separate actual global-K consumer is outside this review.

Reviewer: Codex subagent `/root/actual_meridian_next_spec`, independently reading the submitted proof bodies and directly relevant supplier definitions. The reviewer previously proposed the F/B/G task specification; that provenance is disclosed. No author mathematical source was changed, no model was launched, and no Lean or dependency-bank rebuild was performed. Existing source-matched kernel build and axiom receipts were inspected. This is not human expert certification of the original Freedman theorem.

## Exact scope and inputs

Author scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_frame_from_thickening/`.

All three principal proofs are in namespace `Poincare4D.ActualFrameFromThickening`:

- `actualFrameFromThickeningTarget_holds` constructs `FreeImmersion d S` from an actual map `F : ℂ × ℂ → X`, its native smoothness and full rank on the open product `Ω × ball 0 ρ`, its literal zero-section identity on Ω, and source rank/interiority on Ω. It supplies no pre-existing frame, quotient basis, complement or full derivative equivalence as an input. It retains `E.H = F`, `E.Omega = Ω`, `E.rho = ρ`, and the specified equality-transported vertical derivative columns.
- `actualPrescribedBranchJetTarget_holds` consumes exact equality on an open original translated room, with a supplied triangular change C. It proves a `BranchJet E.H d x localMap`, retaining that same C and both supplied positive radii. This is intentionally conditional on the open-room equality.
- `actualNormalizedPacketFromEndpointsTarget_holds` consumes the original `d/S/P/G`, positive ε, a sign for each original representative, and an actual F with smoothness/rank/zero plus the two canonical endpoint equations on `closedPolydisk ε`. It constructs a **new** `CompatiblePlumbingData d S P` with both maps equal F, both open source sets equal `G.Omega ∩ G.jets.free.Omega`, both normal radii equal `min G.rho (ε/2)`, source radius `min G.delta (ε/2)`, unchanged original rooms, and the two identical canonical changes at each representative.

The full types are frozen in `source/FrameThickeningTarget.lean:16,36` and `source/FrameThickeningAssemblyTarget.lean:23`. The three expanded consumers in `source/FrameThickeningConsumers.lean:13,32,45` visibly repeat those hypotheses and conclusions, then apply the corresponding proved target. In particular, the last consumer is not a theorem asserting the existence of F or the endpoint equations from G alone.

## Mathematical checks

Paths in this table are relative to the author scope's `source/`, unless prefixed by a supplier name.

| Check | Verdict | Source and independent reasoning |
|---|---|---|
| Native manifold models | PASS | `ManifoldRelativeTarget.lean:10–12` defines `IPlane = 𝓘(ℝ,ℂ)`, `ICoord = 𝓘(ℝ,ℂ×ℂ)`, `JFour = 𝓡∂ 4`. The proof retains the given native atlas and four-dimensional half-space target. It does not replace X by a Euclidean model or assume its entire boundary is absent. |
| Local zero-section differentiation | PASS | `FrameThickeningHorizontal.lean:16–34` obtains eventual equality on the neighborhood Ω of z. The chain rule differentiates the actual inclusion `y ↦ (y,0)` with derivative `inl`; eventual-equality congruence compares the composite to d. No equality outside Ω is used. |
| Equality-certified fibre transport | PASS | `ActualSelfPairsTarget.lean:18–20` defines `tangentTransport` by substitution along a real equality. The equality is `F(z,0)=d(z)` everywhere it is used. `DoublePointDerivative.transport_apply` simplifies its model representative, but does not supply parallel transport between unequal points. |
| Full derivative equivalence | PASS | `FrameThickeningMain.lean:25–42` transports the actual full derivative to `TangentSpace JFour (d z)`, composes two injective maps, proves real dimensions 4=4, and derives surjectivity. `LinearEquiv.ofBijective` therefore has the actual derivative as its underlying map. No arbitrarily chosen finite-dimensional equivalence replaces that derivative. |
| Literal horizontal block | PASS | `FrameThickeningMain.lean:43–44` uses the proved local horizontal derivative equality. The horizontal block of L is precisely `mfderiv IPlane JFour d z`, not merely another map with the same range. |
| Literal normal quotient | PASS | `ImmersionFrameTarget.lean:25–26` is the quotient of the actual tangent fibre by the range of that original derivative. `FrameThickeningQuotient.lean:21–27` uses `A = prodComm.trans L` so `tangentPart A(a)=L(a,0)` and `normalPart A(w)=L(0,w)`. The submodule equality is derived from the horizontal block equality. |
| Basis identification | PASS | `FrameThickeningQuotient.lean:27–36` transports **Complex.basisOneI** through the inverse of the actual normal quotient equivalence and the proved submodule equality. Applying the quotient equivalence proves each basis vector is the class of `L(0,Complex.basisOneI i)`. The unrelated, arbitrarily chosen `normalComplexEquiv` is not identified with this basis. |
| Entire vertical derivative, not only two values | PASS | `FrameThickeningMain.lean:45–57` first proves the two basis-column equations and then applies `Complex.basisOneI.ext` to obtain equality of the linear maps on every w. `frameColumn` is the basis-construction map, with the matching supplier evaluation lemma. |
| Smoothness in the genuine total bundle | PASS | `FrameThickeningColumns.lean:34–54` builds the actual source tangent section `z ↦ ⟨(z,0),(0,basisOneI i)⟩`, proves its smoothness in tangent-bundle coordinates, and composes with the smooth native `tangentMap F`. `tangent_bundle_transport` identifies total-space points along the certified base equality. This is stronger than smoothness of a bare array of model coordinates. |
| Honest domain of the section | PASS | `nativeColumn` is extended by zero outside Ω, but `nativeColumn_smooth` asserts smoothness only on Ω. It uses the open product and ρ>0 to obtain an actual neighborhood of `(z,0)`. No smoothness across the exterior cutoff is claimed. The record's `JFour.prod 𝓘(ℝ,E4)` is precisely Mathlib's tangent model. |
| Every FreeImmersion field is supplied | PASS | `FrameThickeningMain.lean:58–73` fills the original record with the actual Ω, ρ and F. Rank/interiority are explicitly inherited; smoothness, zero law, complete jets and normal frame are proved or passed from their stated native inputs. There is no circular call to a desired frame-existence theorem. |
| Branch source-model compatibility | PASS | `FrameThickeningBranch.lean:16–26,37–49` explicitly proves the smooth translated map from ICoord to `IPlane.prod IPlane` and its identity derivative. It does not silently replace the two source models or compare a coordinate derivative to a manifold derivative without this chain rule. |
| Prescribed branch jet and basepoint | PASS | `FrameThickeningBranch.lean:27–61` differentiates equality on the genuine open room. Its `center_eq` supplies equality of the two bases appearing in `tangentSpaceCast`; this makes the otherwise purely implementational cast mathematically legitimate. The resulting field is the exact `native_full_jet` of the existing BranchJet record. |
| Original axis and prescribed C/radii | PASS | `FrameThickeningBranch.lean:62–74` sets the fields to C, δ, ρ definitionally and derives the whole original axis on the source ball from the same open-room equality plus E.zero. It does not choose a more convenient shear or silently shrink this leaf's radii. |
| G′ source and radii are genuinely admissible | PASS | `FrameThickeningAssembly.lean:30–64` proves openness and S containment of the intersection, positive shrunken radii, product-domain containment, and source closed-ball containment in `interior S` by shrinking G's original source balls. Both branch rooms consequently lie in the intersection, including the old free source. No original fixed closed normal ball is claimed invariant under a future K. |
| New free and branch records | PASS | `FrameThickeningAssembly.lean:43–47,65–85` first extracts a fresh E from F, then invokes the prescribed branch theorem twice for that same E.H, using the endpoint equations. It does not keep G's old free derivative or its old branch jets. `G'.jets.rooms = G.jets.rooms` preserves the original finite-room data and original P/centers. |
| Both H fields are F | PASS | `FrameThickeningAssembly.lean:90–116` explicitly sets the final H to F, uses E as the free packet, and returns `hEF` for its free H. It proves the actual source/radius and change identities. This eliminates the important old-free-H/final-H mismatch in the earlier G interface. |
| Same-sign canonical swap | PASS | `FrameThickeningAssemblyTarget.lean:15–19` defines `(u,w) ↦ (u,planeTwist σ w)`. `canonical_transition` proves `Λ⁻¹ ∘ swap ∘ Λ = (twist w,twist u) = signedSwap σ`, using involutivity. The same σ occurs in both branches as an explicit endpoint input, not as an unproved conclusion from contractibility. |
| Scope of actual chart transition | PASS | The inherited `actual_local_transition` is an algebraic identity using the same original chart and swap. Its all-z form is an identity of the total extensions of the chart functions; it does **not** assert that every z lies in the genuine chart domain. The meaningful local matching fields are separately supplied on positive original rooms. |
| Expanded raw/native consumers | PASS | `FrameThickeningConsumers.lean` exposes the explicit source rank/interiority and F endpoint hypotheses. It neither chooses another original immersion/packet nor changes generic S into a disk. No success premise is omitted from the written expanded type. |

No additional orientability assumption is required by this *conditional* record construction: the supplied endpoint equations already state the common sign on the actual F. Producing those endpoints from an arbitrary original G needs the separate actual ambient-orientation/sign/global-K results. This review does not infer sign agreement from contractibility of S.

## Kernel and safety evidence

The eleven current owned source files were checked against their bytes in `dda0b1ea4752974d2b2cb59d5df15b0faa9a2661` and against the source digest in their existing successful receipts. All eleven matched and had `exit_code = 0`. Only these scoped sources were compared; no whole-library object bank or full manifest was rehashed.

`source/FrameThickeningAudit.lean:12–59` scans the environment with `setExporting false`, attributes declarations by their owning module rather than a public-name prefix, and includes all eleven owned modules. It checks each declaration's transitive axioms against `propext`, `Classical.choice`, `Quot.sound`; rejects an owned axiom, unsafe, partial, or implementedBy declaration; requires each owned module to contribute declarations; and checks all six expected producers/expanded consumers exist.

`build/FrameThickeningAudit-001.json` records official Lean 4.35.0, exit 0, finished `2026-10-22T10:16:50.527646+00:00`. Its log records **ALL24**, **11 modules**, **0 private declarations**, **6 internal/generated declarations**, all standard-three-axiom dependencies. The four explicit `#print axioms` outputs cover the F/B/G producers and the expanded endpoint consumer, each with precisely those three standard axioms. The final gate has no warnings. The source compilation history honestly retains 82 style warnings and seven unsuccessful attempts; this review does not describe the whole packet as warning-free.

The gate checks unsafe/partial/implementedBy status for owned declarations, and transitive axiom dependencies. It is not a newly run transitive source audit of every imported implementation. Direct mathematical suppliers relevant to the model, tangent transport, quotient, basis and chart transition were inspected as listed in `SOURCE_PINS.json`. Existing dependency receipts are reused.

## Remaining consumer boundary

| Obligation | Status after this packet |
|---|---|
| Derive the actual free frame and full jet from a supplied native full-rank F | PASS |
| Derive a prescribed branch jet from actual open-room equality | PASS |
| Reconstruct a new original d/S/P packet with canonical changes from the stated F endpoints | PASS |
| Produce `F = G.H ∘ K₁` and eliminate its smoothness/rank/zero/canonical endpoint hypotheses in the real original context | EXTERNAL to this review; root's separate `actual_canonical_plumbing_realization` consumer |
| Identify the resulting original source-disk plumbing with a standard finite disk pair, including whole-boundary markings | NOT PROVED here |
| Prescribed Whitney framing obstruction zero, geometric Whitney disks/DET, arbitrary Casson standardness, marked cancellation, same-W product and original Poincaré | NOT PROVED here |

**Acceptance recommendation:** accept F/B/G as the exact conditional native producer stated above. It can be consumed immediately by the actual global-K assembly. No amendment to these proof bodies is requested by this scoped review, and no overall project completion percentage is changed.
