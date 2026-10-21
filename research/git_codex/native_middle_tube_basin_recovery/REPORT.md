# Actual original closed-middle-tube basin recovery

AUTHOR PROOF COMPLETE for the two unchanged DS193 targets. Official Lean 4.35 target001, main001 and Audit001 all exit0 clean. Independent semantic review PENDING; human expert NOT_REVIEWED; original theorem NOT_COMPLETE.

The public theorems in `Poincare4D.NativeRelativeCriticalSwap.NativeMiddleTubeBasinTargets` are:

- `nativeMiddleTubeSheetInverseTarget_proof`: the actual q-coordinates of EVERY point in the literal original closed middle tube equal the selected transition sheet at its actual zeta; its zeta norm is at most the positive tube width; and its actual orbit at time g(x)-c1 equals that SAME flowed transition sheet.
- `nativeMiddleTubeBasinTarget_proof`: from the same raw inputs and the SAME C, produce delta0>0 with delta0^2<epsilon and 2delta0^2+2nu<rmq^2, such that for EVERY 0<deltaPrime<=delta0 the ENTIRE original closed middle tube is contained in the original actual F.indexZeroBasin p hp.

The exact target source was copied BYTE FOR BYTE from frozen DS193 and remains SHA256 `4fc35d4501c34203b0da9abc80907faa7dfd702addf8f520dd3ea155a8edbd05`. It is not weakened. The raw hypotheses remain the actual physical-boundary capped W/g/D/F, global hg, original critical memberships, epsilon>0, r0^2<2epsilon and 8epsilon<rm^2 at each critical chart, gp+2epsilon<gq, the SAME CanonicalBufferCone C and explicit T2Space. There is no FullConsts, Good, desired regular-band/capture/sheet-inverse/basin-inclusion or successful width certificate input.

The new proof derives the genuine canonical open regular band from the actual DS184 nativeCancellationBuffers producer and C's fixed lo/hi/nu equations. It derives the margins between the canonical lo/hi and the literal half-eta closed height endpoints from the same positive bufferEta. Existing closedFlowTube_subset_orientedTube turns the initially weak closed coordinate orientation into the actual strict selected orientation using the real q-level equation and positive nu.

The proof then DIRECTLY CALLS the already public Claude helpers `CancelHdB.w_eq_sheet_ζ` and `CancelHdB.flowedSheet_ζ` on those actual data. It does not repeat their one-dimensional negative-coordinate uniqueness argument. The only new norm step identifies the literal closed q-coordinate witness with the actual chart inverse, combines its quadratic bound with `TransverseField.normSq_negPart_w`, and obtains the CLOSED bound norm(zeta)<=deltaPrime. Both closed height faces and equality at the width boundary are retained.

For the whole-tube basin theorem, the proof internally calls the actually proved DS192 nativeSheetNeighborhoodTarget_proof. It chooses delta0=min(r/2,sqrt(epsilon)/2), derives nu<epsilon from the canonical upperEps formula and the original q radius inequality, and obtains the width bound from the original 8epsilon<rmq^2. For any smaller positive width, norm(zeta)<=deltaPrime<=delta0<r makes DS192's SAME actual flowed sheet lie in the original p chart image N^2<3epsilon. The original 8epsilon<rmp^2 places it inside the original open p model ball, hence in the actual basin at time0. `F.flow_mem_indexZeroBasin_iff C.data.hkp` transfers this membership back along the SAME actual orbit at the arbitrary REAL time g(x)-c1. This time may be negative near the lower height face; no sign premise is added and no face is removed.

This is a genuine width-family producer BEFORE choosing FullCancelConsts, so there is no constants/Good selection cycle. It supplies the middle-support basin premise needed by a later other-arm/full-support avoidance consumer. It proves no full Good, modified-field escape, cancellation, DET, product or CH-standardness statement.

## Provenance and recovery

Before any new mathematics was written, the specifically requested PID39826 and runner39825 were checked with os.kill(pid,0); both raised ProcessLookupError. No original/active source, state, UI, Git or old dependency object was changed.

The complete DeepSeek DS193 draft is preserved read-only at `snapshots/DS193-uncompiled-full-draft.lean.txt`: 16529 bytes, SHA256 `ea3dc1c2173a898efa40af97000c73627cda77bd89f9e4e96f4121308fb452b5`. It was an uncompiled STEP_LIMIT draft, not an accepted proof. The original frozen target is separately preserved read-only. `snapshots/PROVENANCE.json` records the source paths, hashes, mixed attribution and process check.

Mixed attribution: DeepSeek authored the initial DS193 uncompiled raw-band/width/basin proof outline. Codex recovered the actual checked proof in this new scope, corrected the width monotonicity and literal chart use, and replaced the draft's repeated one-dimensional geometry with Claude's existing public sheet helpers. DS192 supplies the actual selected-sheet neighborhood. The earlier prep omission of those public helpers is acknowledged; no mathematical success is attributed to the uncompiled draft.

## Actual validation

- `NativeMiddleTubeBasinTarget-001`: official4.35 exit0, unchanged target bytes.
- `NativeMiddleTubeBasin-001`: official4.35 exit0 clean, 13.00s; source SHA256 `efb1acd16efc9c7c6afba1c8f162086c86c035ec28575566ebd0bc3640da090f`.
- `Audit-001`: official4.35 exit0 clean, 17.34s. ALL11 target/main owned declarations (Target8 + Main3), including private/generated declarations, pass standard-three-axiom and safety checks. Both exact raw target examples separately pass the same axiom/safety checks. Allowed axioms: propext, Classical.choice, Quot.sound. No owned custom axiom/sorryAx/unsafe/partial/implementedBy.

No recovery compile failed; every actual attempt, source snapshot, compiler log and source-bound receipt is preserved. The preexisting DS193 uncompiled draft is retained in full with its honest status. Twelve narrowly selected frozen source hashes and four frozen object hashes match. There was no bank rebuild or public-API census. Existing environments are inherited with only the new own objects directory prepended.

`exact-types.txt` contains the complete target definitions and terminal/gate output. The actual .olean is immediately usable with this scope's objects directory first. Root owns commits, integration and independent review.
