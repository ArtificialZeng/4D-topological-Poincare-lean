# LEAD-008 — q-side remainder to the original bottom

Author: Codex CLI #2, proof engineer under Claude. Worktree: codex-2. No Git commands, model dispatch, coordination edits, or writes to other scopes/worktrees were used.

Status: AUTHOR_VERIFIED. The full q-side bottom Core and Final compile. The final all-owned/std3/safety and expanded-consumer gate PASS (181 production declarations, plus all 13 retained diagnostic declarations in a separate gate). The support cases Core compiles with the frozen DS203 proposition explicit; no unconditional support cases Final is claimed while DS203 lacks a passing proof receipt.

## Frozen targets

`source/NativeQSideBottomTarget.lean` was compiled first as Target001 and has not changed since. SHA256: `78b34929116626f6201803714b34bdd00ae49fadf08b5aae658f929f5402d928`. Freeze receipt: `build/NativeQSideBottomTarget-001.json`; binding: `TARGET_FREEZE.json`.

There are two raw producers, with the SAME original W/D/F/g/hg/hp/hq/ε/hchart/hlt/C/K/G and ANY supplied Φ integral to the SAME canonical field:

- `NativeQSideBottomTargets.nativeQSideBottomTarget`: supplies the twelve fields of `QSideBottomConclusions`. These are the original lower-face-to-bottom, negative-until, negative-exit, negative-face, negative-bottom, Q-face-bottom, q-negative membership, axis-until, axis-reach-q, axis-bottom, positive-to-axis and zero-signed-positive-to-negative implications. Desired stay, exit, face, bottom or tube certificates are not producer inputs. Face and until conditions occur only as the original local hypotheses of the proved implications.
- `NativeQSideBottomTargets.nativeSupportCasesTarget`: every actual total support-carrier point belongs to the actual p closed ball, actual middle carrier/slab, or literal Q.

The negative coordinate/actual regions, q axis coordinates/actual axis, and closed nonpositive chart region are literal ports of CancelFlowQ 879–887 and CancelFlowQ2 49–70. Existing literal Q, q positive region, p closed ball and actual middle carrier are imported unchanged. The Target contains no DS203 premise.

## Passing proof receipts

- `build/NativeQSideGeometry-003.json`: geometry, numeric and support-coordinate inclusions; actual middle carrier ⊆ actual p basin; actual basin exclusion after old-flow descent below a; old-trajectory avoidance comparison.
- `build/NativeQSideDynamics-005.json`: compact/closed actual regions, chart inverse geometry, actual DS198 positive-square antitone estimate and signed-nonpositive barrier from LEAD004's actual rate bound.
- `build/NativeQSideFaceBottom-006.json`: `NativeQSideBottom.exists_f_le_a'_of_face`, on the actual given Φ; no additional hypothesis.
- `build/NativeQSideBarriers-004.json`: actual negative-region-until and q-axis-until barriers, plus the actual strict signed-axis derivative.
- `build/NativeQSideConclusions-002.json`: actual negative and axis exit/first-hit/bottom conclusions, q membership, and both q positive-region special cases.
- `build/NativeQSideOutside-001.json`: forward avoidance comparison for the actual given Φ, reusable by LEAD-005.
- `build/NativeQSideSupport-001.json`: actual low-middle-to-p-closed-ball inclusion and `NativeQSideBottomCore.nativeSupportCasesTarget_of_tubeHigh`, with DS203 explicit.
- `build/NativeQSideBottomCore-001.json`: full raw twelve-field producer, `NativeQSideBottomCore.nativeQSideBottomTarget_holds`; standard three axioms only.
- `build/NativeQSideBottomFinal-001.json`: `Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomFinal.nativeQSideBottomTarget_holds`, exactly the frozen raw producer; no temporary mathematical hypothesis.

- `build/AuditQSideBottom-001.json`: exit 0; ALL181, all twelve independently expanded raw consumers, and the explicitly conditional DS203 support consumer pass. Only propext/Classical.choice/Quot.sound; all private/generated declarations included; no unsafe/partial/implementedBy.
- `RECEIPT.json` and `build/CurrentReceiptCheck-001.log`: every accepted current source/object matches its passing receipt; frozen targets unchanged.

Each command is `python3 environment/build.py MODULE`, from this scope (or the same script by worktree-relative path). Official Lean 4.35.0 Release, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc; see `environment/compiler-version.txt`. Actual commands, cwd, source hashes before/after, snapshots, environment hashes, logs, timings and object hashes are retained in the receipts. Existing suppliers were imported read-only, never rebuilt here.

## Actual proof route and newly supplied tools

`F.exists_exit_mem_leftTube` supplies the genuine old-flow segment from the lower face to height g(q)−ε. The actual model ODE proves negative-square growth, constant norm product, and preservation of the negative signed orientation. `G.harm` supplies the second genuine old-flow descent. Both segments are proved to avoid the actual total carrier before using uniqueness to identify their endpoints with the given Φ; time composition then gives g≤a.

The middle-carrier basin inclusion uses the existing actual sheet-inverse producer and this SAME G.hHσ, not an unrelated width ceiling. Native `F.critical_le_flow_of_mem_indexZeroBasin` proves the original basin exclusion. Actual p/q support-coordinate bounds and chart disjointness exclude both push supports; basin exclusion excludes the middle support.

For negative regions and the axis, the already-proved finite Q exit suffices once the local barriers and subset inclusions are known. This avoids redoing Lyapunov finite-exit proofs. Closed-set first-hit uses the real LEAD002 pure topology theorem. All closed-time-segment/barrier and face conditions are derived from the actual chart ODE, DS198 and the real same-field rate/axis-sign suppliers. No Boundaryless instance on W and no replacement flow is introduced.

New named native tools for LEAD-005 to reuse (namespace `Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom`):

- `flow_eq_cancellationFlow_of_avoid` in `NativeQSideOutside`: Φ avoids carrier on Ico → F.flow=Φ on Icc.
- `cancellationFlow_eq_flow_of_avoid` in `NativeQSideGeometry`: F.flow avoids carrier on Ico → Φ=F.flow on Icc.
- `notMem_basin_of_f_lt`, `closedFlowTube_subset_basin`, and `closedFlowTube_low_subset_pClosedBall`.

The generic uniqueness step is the existing LEAD005 `Poincare4D.NativeCancelDynamicsTools.integralCurve_eq_on_Icc_of_agree`, not a duplicate port. The global support-or-bottom first-hit tool is not needed by these q-side proofs and is not claimed here; LEAD005's global assembly remains separate.

## Failures preserved

All failed builds and timeouts remain in build/. A local-notation capture in a section-level hcurve binder produced unresolved parameter metavariables and slow elaboration. Replacing it with the explicit same parameters fixed the issue; all accepted proof statements retain the intended C/K. The diagnostic TypeProbe is retained under build/ with its receipt/object and is not imported by production proof modules. Its entire 13-declaration private/generated scope is separately audited by `build/AuditQSideProbe-001.json` (exit 0; `LEAD008_DIAGNOSTIC_ALL_OWNED_STD3_SAFETY_PASS`). All 194 owned production/diagnostic declarations are therefore checked; the diagnostic module contributes no theorem to the q-side proof. Membership, beta-reduction and flow-time-order rewrites were corrected in subsequent snapshots. Linter warnings concern unused section parameters; they are not proof holes.

The wrapper streams diagnostic output and uses a bounded 240-second proof build timeout, 900 seconds for the all-owned audit. This changes no mathematical premise or compiler safety setting.

## Remaining scope

The twelve-field q-side bottom result has no mathematical input beyond the frozen raw data. The separate support-case Core still requires `NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget` (DS203). `DS203_TARGET_PIN.json` records its exact frozen source; its current proof attempt is timed out, not passed. Once its genuine passing proof is available, the support Final can consume it directly. No proxy success assumption has been moved into either raw Target.

This is not LEAD005's reaches_bottom, the LEAD006 crossing region, whole-strip cancellation, product assembly, Whitney/DET or the original 4D topological Poincare theorem. Those are not proved or submitted by this scope. Independent semantic review is not claimed. The leader commits this scope under the no-Git session rule.
