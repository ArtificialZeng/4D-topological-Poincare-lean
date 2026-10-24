# TWO_LIFT_OPPOSING_REVIEW — CLAUDE-BOUNDED-OPPOSING-REVIEW (integration `0fd4a1237`, Q4 update `05fc4cf4b`)

- Reviewer: Claude-Q (`agent/claude-q`). Read-only and bounded; ACK `738d87a37`.
- Inputs (root, `agent/codex-desk`):
  - `cbcec10a7`, the opposing incidence ledger;
  - `509f08e1e`, the opposing native transversality.
- `src` below means `research/git_codex/actual_phase_lift_compression_repair/source/`, read with `git show` at those
  commits. The ledger files are identical at both commits.
- For Q4, as instructed by `05fc4cf4b`: root's proved third-core track incidence (`724f370fc`, handoff `f88321fbe`,
  freeze `d3cfa6719`) is consumed as an input and is **not reviewed here**. Root's live `TwoLiftWhitneyLoop*` files and
  `4cd24e9cf` were not read.
- No recompilation of unchanged code and no library-wide hashing. Targeted read-only checks:
  - the live oleans of `TwoLiftOpposingLedgerTarget`, `TwoLiftOpposingTransverseTarget`,
    `TwoLiftOpposingTransverseMain`, `TwoLiftResidualIncidence` and `ThirdCoreTrackTarget` equal their committed
    receipts;
  - committed source equals the receipt source.
- **Method disclosure.** Besides my own reading, I ran read-only adversarial verifier subagents: same model, no file
  writes, no compilation, no edits anywhere, no authorship. They covered Q1/Q3, Q2 and two Q4 interface surveys, plus
  one Q4 cross-check. Their findings agree with mine below. Where a citation comes from them, I re-checked it.
- **Authorship.**
  - Root bodies: none is mine.
  - Not mine either (`agent/claude` lane): the incoming atlas, marked chart, torus neighbourhood, child torus and
    meridian lemmas cited in Q4.
  - Mine: `child_depth2_mem_positiveBoundary`, used only as a citation.

## Verdicts

| question | verdict |
|---|---|
| Q1 witness after `f`; ONE witness keeps the iff, the signed caps and both transversality facts | **PASS_WITH_SCOPE** |
| Q2 native transversality derived from the explicit ORIGINAL torus/`f` transversality | **PASS_WITH_SCOPE** |
| Q3 residual involution keeps both source parameters and the ambient point; no illicit claims | **PASS_WITH_SCOPE** |
| Q4 original C3 instantiation | **OPEN**: precise obstruction plus the first exact producer obligation below |
| DEFECT | **none found** |

## Q1 — PASS_WITH_SCOPE

**Quantifier order.**
- `twoLiftOpposingLedgerTarget` (`src/TwoLiftOpposingLedgerTarget.lean:31-53`) binds
  `Y [CompactSpace Y] f y0`, `Continuous f` and `OriginalSingleTorusIncidence` at `:37-39`.
  - Only then: `∃ d ε a b θ ell` at `:40`, and `∃ p` at `:50`.
- `twoLiftOpposingTransverseTarget` (`src/TwoLiftOpposingTransverseTarget.lean:37-63`) is the same: the premises on `f`
  at `:43-48`, then `∃` at `:49`.
- So `ε` may depend on `f`.

**One producer call.**
- `src/TwoLiftOpposingLedgerMain.lean`:
  - `:32` takes `r` from `exists_transition_annulus_avoiding_opposing … f … hi`, a function of the actual `f`;
  - `:33-36` is the single call `actualTwoLiftCompressionTarget_holds … (min ρ r)`;
  - `:39` fixes `S` once.
- The same `S`, `p` feed the four pieces:
  - `SignedPair` (`:42-46`, the producer's own `hlo/hup`, tUpper `-δ`);
  - `p` (`:48-50`, `unique_central_opposite_hit`);
  - `NativeNormalTransverse` (`:55-57`);
  - the iff (`:58-77`).
- `src/TwoLiftOpposingTransverseMain.lean:33-36` makes the same single call. `NativeSheetTransverse` is produced at
  `:59-61` and is returned in the same `refine` at `:62`.

**The iff holds for every `(q, y)`.**
- Backward direction: `:76-77`.
- Forward direction, `a ≤ |sh q|`:
  - `actual_noncentral_positive_coordinates` (`src/TwoLiftOpposingAvoidance.lean:32-60`) puts every non-core point,
    including the cap transition annulus, at positive relative phase inside `annulus r`;
  - avoidance (`:65-94`) then excludes `f`;
  - the distinguished hit has relative phase `-1` (`:85-87`).
- Forward direction, `|sh q| < a`: the middle-cylinder formula lies on the unit torus. `hi.2` gives
  `(q-image, y) = ((u,-β), y0)`, and `hu` gives `q = p` (`LedgerMain:67-75`).

**Scope.**
- `original_opposing_residual_involution` (`src/TwoLiftResidualIncidence.lean:90-117`) consumes the ledger target, not
  the transverse target. No single theorem packages `NativeSheetTransverse` with the involution.
- `residual_from_complete_incidence` (`:38-86`) is generic in the witness, so a consumer can apply it to the transverse
  witness.

## Q2 — PASS_WITH_SCOPE

**Hypothesis.** `NativeSheetTransverse 𝓘(ℝ,ℝ×ℝ) JY (originalTorusPatch c u β) f 0 y0` (`TransverseTarget:47-48`) concerns
only the original torus patch (`:15-19`) and `f`. It contains no sphere, filling, profile or selected sphere point.

**Definition.** `NativeSheetTransverse` (`:23-32`) is a genuine continuous linear isomorphism `dS_p ⊕ df_y ≅ ℝ⁴`, built
with actual `mfderiv`. The only transport is `▸` along an equality of the SAME ambient point. `TangentSpace JFour x` is
definitionally `ℝ⁴`, and `same_point_tangent_transport` (`src/TwoLiftOriginalTorusGerm.lean:52-55`) makes it the
identity. Every derivative is therefore expressed in the chart at the one point `S p = T0 0 = f y0`.

**Derivation** (`native_opposing_transverse_from_central`, `src/TwoLiftOpposingNativeCore.lean:16-90`).
- `A = dS_p`, `B = df_y`, `C = dT0_0`, `N = dN0_0` and `Q = d(chartRadialSq c)_{S p}` are the actual `mfderiv`s
  (`:50-54`).
- Three germ facts, each with proved differentiability (`:45-49`):
  - `Q∘A = 0` from the open-neighbourhood germ `sphere_radial_readout_germ` (`:55-61`);
  - `Q∘C = 0` from `torus_radial_readout_germ` (`:62-70`; germ at `TwoLiftOriginalTorusGerm.lean:35-49`);
  - `Q∘N = 2·id` from `radial_disk_readout_germ` (`:71-80`).

**Linear algebra** (`transverse_kernel_replacement`, `src/TwoLiftOpposingLinear.lean:13-50`). The only inputs are the
original isomorphism `L` for `(C, B)` and the immersion `A`. Nothing about the new sphere's transversality is assumed.
- `R∘B` is surjective, using `L` and `N`.
- `R∘B` is injective by equal `finrank`.
- `A.coprod B` is injective.
- `dim 4 = 4`.

**Geometry.** In the central cylinder the sphere lies literally on the original torus (`hmid`). So
`im A = im C = ker Q`, and transversality to the torus is transversality to the sphere.

**Boundary model.** The model is `𝓡∂ 4`, and the retained point is in the target of the boundaryless marked chart. The
chain rule needs only the proved `MDifferentiableAt` facts.

**Scope.**
- Transversality holds at the single retained point `p` only. Nothing is said about `f` meeting the caps.
- The premise `MDifferentiableAt f y0` is unused (`_hfm`, `TransverseMain:26`). This is harmless: the isomorphism forces
  `df ≠ 0`.

## Q3 — PASS_WITH_SCOPE

**The residual involution.**
- `residualIncidences S f p = {x | S x.1 = f x.2 ∧ x.1 ≠ p}` (`src/TwoLiftResidualIncidence.lean:17-19`) keeps BOTH
  source parameters `(q, y)`.
- `e (q, y) = (capReflect q, y)` (`:61-69`) is a homeomorphism of the whole residual subtype:
  - it fixes the opposing parameter `y`;
  - it keeps the ambient point, `S (capReflect q) = S q = f y` (`:54-58`, `:84`);
  - it is involutive (`:80-81`) and fixed-point-free (`:85-86`, `reflect_ne_of_mem`).
- Every incidence is the distinguished pair or a cap pair carrying `SignedPair` (`:71-79`).

**What is not claimed.** No statement in the nine modules claims generic position, finiteness, transversality of `f`
with the caps, π₁ labels, Whitney loops, or embedded/framed disks. The docstrings disclaim them (`LedgerTarget:16`,
`:29-30`; `TransverseTarget:35-36`).
- `SignedPair` (`actual_compression_whole_image_ledger/source/WholeImageTarget.lean:17-28`) carries the
  two cap sheets' actual frames and derivative columns at the literal paired points, and
  `localSign(frame', B) = −localSign(frame, B)` for EVERY opposing `4×2` matrix `B`. So the two local coefficients
  against any opposing tangent data are opposite.
- It does NOT assert that `f` is transverse to a cap: a local sign may be `0`. No residual count or sign sum is
  claimed.
- The deep caps coincide as maps, so the residual set may be infinite or empty.

## Q4 — OPEN: obstruction and the first exact producer obligation

**1. The marked torus is the INTERIOR torus.**
- `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit` (claude
  `actual_incoming_native_cut_nullity/source/IncomingMarkedChartConsumer.lean:48-55`):
  `fVal T v (ieMarkedChart T v hT j ((z:ℂ),(β:ℂ))) = TorusNeighborhood.innerTorPoint T v j (z, β)`.
- This is realization radii `(7/64, 3/16)` (`innerTorPoint = collarPoint (u, innerCentre)`,
  `TorusNeighborhoodTarget.lean:120-123`; radii `MarkedAtlas.lean:228`).
- It lies in the physical interior of `v` (`TorusNeighborhood.chart_not_boundary`, `InnerChart.lean:308-316`). It is
  NOT the face-B torus `ThreeStageMeridian.childTor` (radius `1/8`, which lies in `boundarySet`).

**2. The bare child core is not an instance.**
- A depth-2 point never equals an interior point of its depth-1 parent:
  - `ThreeStageSmoothAtlas.child_ne_parent` (claude `OutsideSeamAtlas.lean:92-100`);
  - equivalently `child_depth2_mem_positiveBoundary` (mine, `CollarSurjectivity.lean:129-143`) with
    `CoreFramedTubeBridge.explicitAttachMap_mem_boundary`.
- So for every `f` with values in `range (blockIn T 2 w)`, in particular `ThreeStageMeridian.coreImage T 2 w`, the first
  conjunct `f y0 = c (u,-β)` of `OriginalSingleTorusIncidence` (`LedgerTarget:21`) is false. The targets are vacuous
  on the bare child core.
- This agrees with root's pointer: the extended C3 includes the original attachment track.

**3. Input used.** Root's `Poincare4D.ActualThirdCoreTrack.thirdCoreTrackTarget_holds` (`724f370fc`; target at
`d3cfa6719 src/ThirdCoreTrackTarget.lean`), not re-reviewed.
- It states: `thirdCoreTrack T w t z = innerTorPoint T v j u ↔ t = 1/8 ∧ z = z₀ ∧ u = crossingAngles (sign)`.
- The concrete hit is `thirdCoreTrack_at_crossing`.
- Both of my Q4 surveys independently reached the same mechanism: the `v`-SDR moves boundary radii `(1/8, r₂)` to
  `((1−t)/8, (1+t)r₂ − t/4)`, which reaches `(7/64, 3/16)` only at `t = 1/8`, `r₂ = 7/36`.

**4. First exact producer obligation (proposed, NOT proved, NOT frozen, not a Codex source).**
- File: `proposal/TruncatedExtendedC3Proposal.lean`. It elaborates on root's committed environment (probe run
  `002-Proposal`, exit 0).
- Statement: `truncatedExtendedC3IncidenceTarget`. For every `T`, no-terminal premise `hT`, and depth-two `w` with
  `(v, j) = T.children 1 w`, there exist `t₁ ∈ (1/8, 1)`, `z₀`, `u`, `β` and ONE
  `f : SourceDisk (kinkCount 2 w) ⊕ {p : I × ThirdCircle // p.1 ≤ t₁} → ieSet T v` with:
  - `CompactSpace` of the source, and `Continuous f`;
  - `fVal (f (inl x)) = blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w) x)`: the literal child core disk;
  - `fVal (f (inr p)) = ActualThirdCoreTrack.thirdCoreTrack T w p.1.1 p.1.2`: the literal original track;
  - the literal child-core seam, `thirdCoreTrack T w 0 z = blockIn T 2 w (coreDisk ⟨z, _⟩)`;
  - the marked phases `((u:ℂ), −(β:ℂ)) = crossingAngles (T.sign 1 v j)` as complex numbers;
  - `ActualPhaseLiftCompression.OriginalSingleTorusIncidence (ieMarkedChart T v hT j) u β f (inr ⟨(1/8, z₀), _⟩)`.
- That is exactly the input of `twoLiftOpposingLedgerTarget` (after `haveI` of the compactness), for the ORIGINAL
  truncated extended core.
- Existing declarations for a proof:
  - **Footprint.**
    - Child core in `saSet`: `FiniteNormalPushOff.pushOff_zero`,
      `ActualSeamAtlasNullityDispatch.pushOffInterior_holds`, the child CP3 charts, `seam_mem_saSet`,
      `FiniteCorrectedOuterMark.correctedMark_center`.
    - Track `0 < t ≤ t₁` in `depthOneSet`: `ThreeStageMeridian.track_props`, `explicitAttach_ne_outerMark`,
      `CoreFramedTubeBridge.explicitAttachMap_mem_boundary`.
    - `t = 0` in `saSet` through the corrected seam.
  - **Seam.** `FiniteNormalPushOff.pushOff_outerCircle`, `correctedMark_center`,
    `InfiniteCorrected.adjacent_block_equal_iff`. The depth-0↔1 analogue is `ThreeStageMeridian.attachCylinder_zero`;
    root's pointer says `StageConnectingMain` (`97ec805eb`) has the literal core-plus-connector adjunction.
  - **Incidence.** `incoming_marked_chart_unit` and `thirdCoreTrackTarget_holds` for the track piece;
    `child_ne_parent` for the disk piece.
- One honest caveat. With a `Sum` source the seam circle is counted twice. That is harmless for this incidence (the hit
  is at `t = 1/8`, not on the seam). An adjunction source is the alternative if the later charted structure needs it.
- **Why exactly this form.** The cross-check refuted two weaker drafts.
  - Truncating the track at `t ∈ [0, 1/8]` puts the unique hit on the source boundary, so the surface ends on the
    torus instead of crossing it. Hence `1/8 < t₁`. And `t₁ < 1`, because `homotopyFun_one_mem_core` puts `t = 1` in
    `C₂(v) ⊆ lowSpine`.
  - A statement with an existential source `Y`, constraining `f` only on a core inclusion, is satisfied by a
    substituted radial disk. Here the source is FIXED as core ⊕ track, and both pieces are literal.
- **Bookkeeping.** For `incoming_marked_chart_unit` the second marked coordinate must be a `Circle` element with
  coercion `−β`, e.g. `Circle.exp (θ + π)`. Root's own track hit already fixes `u` and the phases to `crossingAngles`.

**5. Remaining after this obligation (OPEN, not stated as targets here).**
- A charted 2-manifold-with-corners structure on the truncated source (model over `E2`), as required by
  `twoLiftOpposingTransverseTarget`. Then `MDifferentiableAt` and
  `NativeSheetTransverse 𝓘(ℝ,ℝ×ℝ) JY (originalTorusPatch (ieMarkedChart T v hT j) u β) f 0 y0` at the track hit, i.e.
  the native tangent/transverse unit, and the oriented unit coefficient.
  - Root suggests the nonsingular `2×2` radial Jacobian. The cross-check computed it in `(t, l)` as
    `[[-1/8, 0], [r₂ - 1/4, 1+t]]`, with determinant `-(1+t)/8 ≠ 0`.
  - The SDR is locally smooth there: coefficients `0` and `5/7` lie strictly inside the clip.
  - **Sketch only.** `mfderiv` in the `ieSet` manifold, orientation and sign are unproved.
- Avoidance by the truncation edge `t = t₁`. This is immediate from root's iff (`t = 1/8` only), but must still be
  restated for the assembled map.
- The other ramified C3 pieces, at other kinks or children, against the produced sphere and its caps, in a complete
  assembled dual.
- Distinct from all of the above: generic perturbation, finite signed/π₁-labelled residual ledger, Whitney-loop
  identification, framed embedded Whitney disks, DET. The original theorem is OPEN.
