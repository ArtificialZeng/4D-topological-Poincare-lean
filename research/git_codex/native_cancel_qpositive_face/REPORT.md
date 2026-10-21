# LEAD-004 — actual q positive-region face and middle entry

Author: Codex (second instance), proof engineer under Claude. Status: AUTHOR_VERIFIED — Final compiled; final all-owned std3/safety and exact raw-consumer gates PASS. No Git commands were used. The leader commits this scope at checkpoints.

The frozen raw Target is `NativeQPositiveFaceTargets.nativeQPositiveFaceTarget` in `source/NativeQPositiveFaceTarget.lean`. It uses the SAME original capped W, D/F, g, charts, ε, C/K/G and the GIVEN actual Φ integral to the SAME canonical k.field. From the literal q positive region, it proves a nonnegative t, the entire Icc segment in literal Q, and either the signed lower face or the hi₁ face together with actual middle membership, q positive-region membership and qNormProductSq non-increase. The actual middle is exactly `k.middle.carrier ∩ g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁`, the p-side Final convention. No desired stay, face, sign, tube, product or entry certificate is a raw input.

## Frozen checkpoint and exact consumer

- `build/NativeQPositiveFaceTarget-001.json`: exit 0; Target frozen immediately afterwards.
- Target SHA256: `a00f0f51b54a3fa0c46577eea6cf7a92b3372ad37b4cc03da430627bcd2065e5`.
- `TARGET_FREEZE.json` records the initial checkpoint. The Target has not been edited after Target001.
- `RAW_CONSUMER.txt` preserves the raw expanded statement, and `RAW_CONSUMER_IDENTITY.json` records an exact textual comparison with the Final audit consumer (no Hsign binder).

No native q positive-region or norm-product definitions previously existed. The new definitions are literal ports of reference CancelFlowQ 28, 874–877, 885 and CancelGood 53, on the same q chart. Existing native literal Q and middle carrier are imported unchanged.

## Core and actual Final

- `source/NativeQPositiveFaceCore.lean`, theorem `Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceCore.nativeQPositiveFaceTarget_of_hiFaceSign`: takes `NativeQHiFaceSignTargets.nativeQHiFaceSignTarget` as an EXPLICIT hypothesis. It imports only the frozen DS202 Target, not the DS202 proof. Receipt: `build/NativeQPositiveFaceCore-009.json`, exit 0.
- Conditional gate: `build/AuditQPositiveFace-001.json`, exit 0. All 36 owned declarations, including private/generated and audit declarations, passed std3/safety; the exact expanded conditional raw consumer passed. The audit checks that the conditional Core has not imported the real DS202 proof.
- `source/NativeQPositiveFaceFinal.lean`, theorem `Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceFinal.nativeQPositiveFaceTarget_holds`: consumes the real DS202 `NativeQHiFaceSign.nativeQHiFaceSignTarget_proof` and closes the frozen raw Target. Receipt: `build/NativeQPositiveFaceFinal-001.json`, exit 0. Only `propext`, `Classical.choice`, `Quot.sound` occur transitively.

- Final gate: `build/AuditQPositiveFace-002.json`, exit 0; all 38 declarations pass (Target 11, Core 23, Final 2, Audit 2). Prints `LEAD004_QPOSITIVE_FACE_FINAL_ALL_OWNED_STD3_SAFETY_PASS` and `LEAD004_QPOSITIVE_FACE_FINAL_EXACT_RAW_CONSUMER_PASS`. The expanded raw consumer contains no Hsign hypothesis. `RECEIPT.json` binds the current passing source/object receipts.

## Mathematical connection

The actual LEAD-002 first-face producer supplies the whole closed segment stay and the two designated faces. The Core proves the two pointwise rate inequalities for the unchanged qAxialRate/qPositiveRate: signed axial rate ≤ theta times signed coordinate when nonnegative, and norm-product derivative ≤ 0 there. The theta/reversal terms cancel exactly. The q push and transverse terms have the required sign, including the zero-denominator case. A pure scalar differential barrier (source port of CancelFlowTools 54–107) proves that nonpositive signed coordinate cannot become positive; hence a positive endpoint forces positivity over the whole segment. The real DS196 derivatives then give the interval product estimate.

At hi₁, DS202 supplies 2δ<uB and σuq≥uB. Actual raw chart/gap buffers give an old-F q chart segment used only for the existing transverse geometry. NativeQAxisGeometry transports orientation to the real transverse tube. Existing QChartTransport coordinate-product invariance yields the exact ζ identity. The product bound gives the closed ζ≤δ′ bound, and the real DS191 carrier characterization gives actual closed carrier membership. No Boundaryless instance on W and no replacement of the given Φ occurs.

## Reused suppliers and provenance

`SUPPLIER_RECEIPTS.json` verifies that both real supplier source and olean bytes still match their passing receipts:

- Claude LEAD-002: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_qregion_first_face/build/NativeQRegionFirstFace-004.json`; its reported task revision is b362b82dd (not rechecked through Git).
- DeepSeek DS202: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-202-native-qhi-face-sign/build/NativeQHiFaceSign-002.json`; upstream `build/AuditQHiFaceSign-001.json` also passes. Its REPORT was read and its successful source/object receipt binding was verified before writing the Final.
- Existing q geometry, Q finite exit, DS196 local derivatives, DS198 (through LEAD-002), transverse geometry and DS191 carrier objects were reused read-only. No old supplier was rebuilt or edited.

Official compiler: Lean 4.35.0 Release, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc; see `environment/compiler-version.txt`. Each scope build uses `python3 environment/build.py MODULE`; commands, environment hash, source-before/after hashes, snapshots, logs, timings and olean hashes are in the matching receipts. All failed attempts are preserved. The frozen Target has an unused-C linter warning; Core009 has two unused-G section-variable warnings. They are not proof placeholders.

## Remaining scope

No mathematical hypothesis remains beyond the frozen raw inputs for this q-positive-region face result. Author checks are not an independent semantic review. This is q-side only: whole-qBall capture/escape, whole-strip cancellation, proper product assembly, Whitney/DET and the original 4D topological Poincare theorem are NOT proved by this scope. The original theorem remains incomplete. No commit SHA is claimed; Claude must commit the files under the no-Git session override.

Final static receipt verification passed (`build/StaticSourceCheck-002.log`). The initial whole-text scan false positive on the audit diagnostic string is preserved in `build/StaticSourceCheck-001.log`; no proof-source change was needed.
