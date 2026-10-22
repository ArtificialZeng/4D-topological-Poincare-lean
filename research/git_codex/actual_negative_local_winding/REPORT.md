# Actual negative local winding — author complete

Contract `c17dfa421ae98a91b1e1edcc2a80a80923d894ac`. New exclusive scope only; no Git, new models, UI, foreign writes, supplier rebuilds, or pushes. No new commit SHA is claimed; the coordinator commits this packet.

## Actual proof outputs

All new mathematical declarations are in `Poincare4D.ActualNegativeLocalWinding`.

**Generic analytic producer.** `negativeLocalCircleTarget_holds` proves the unchanged frozen `negativeLocalCircleTarget`. Given a complex function continuous on the specified ball, zero at its center, and its actual invertible real derivative with negative actual determinant, it produces ε>0 below R. For every 0<r<ε it constructs the actual continuous punctured loop `z ↦ f(p+r*z)`, an actual homotopy to `linearLoop A (standardTwist 1)`, and existing `integerWinding = -1`. There is no successful local-degree, nonzero-circle, homotopy, or winding input.

`derivative_error_radius` applies the derivative little-o bound using `C=norm(A.symm)+1` and coefficient `1/(2*C)`. The inverse operator norm estimate proves the error norm is strictly smaller than the linear term on sufficiently small nonzero displacements. The straight homotopy therefore avoids zero. A positive radial homotopy changes `A(r*z)` to `A(z)`. Continuity of the actual loop uses the supplied ContinuousOn hypothesis on the ball. The final integer calculation consumes existing homotopy invariance, real-linear negative naturality, and standard twist winding1; classification/naturality are not reproved.

**Literal C2 quotient consumer.** `negativePatchCircleTarget_holds` proves the unchanged second frozen target for the SAME C2 `completePatch` and `sectionReading`. It retains C2's actual quotient interpretation:

`quotientEquiv q ha [e1] = sectionReading q` in the literal `Four / range(fderiv R completePatch q)` when `aCoeff q≠0`.

It produces small circles `q=(τ+r*Re z,1/4+r*Im z)` entirely inside the actual rectangle interior with `aCoeff q≠0`, and continuous nonzero loops with values exactly `complexify(sectionReading q)` and existing integer winding -1. It also outputs the actual local orientation `det(orientedMatrix(τ,1/4))=+1`.

`NegativePatchLinear` transports C2's actual local derivative through the standard real complex equivalence. The real linear derivative is `(t*A,-t*A/2-2*B)` with `t=2*pi*flatTime'(τ)>0`; the constructed equivalence has the actual real determinant `-4*pi*flatTime'(τ)=-2*t<0`, proved using the existing real determinant formula. `NegativePatchNeighborhood` derives continuity from C2's smooth joint reading and proves the required open neighborhood and aCoeff clearance. C2's patch geometry, derivative formula, and quotient equivalence are reused read-only.

`selected_actual_negative_patch` additionally constructs τ internally from the sealed scalar `crossing_parameter` API and gives the expanded literal output. This has no successful local-index premise. The quotient zero `(τ,1/4)` remains distinct from the sheet crossing `(τ,1/2)`. The preceding C1 old-strip bottom winding0 result is preserved and is not identified with this different patch.

## Exact evidence

- `TARGET_FREEZE.json`: generic raw Target frozen from `build/NegativeLocalTarget-001.json` before any Core/estimate proof attempt.
- `PATCH_TARGET_FREEZE.json`: literal raw Target frozen from `build/NegativePatchTarget-001.json` before its proof attempts. Both frozen sources remain unchanged.
- `CHECKPOINT1.md`: generic Main `build/NegativeLocalCore-002.json`, exact expanded consumer `build/NegativeLocalConsumer-002.json`, and `build/NegativeLocalAuditCP1-001.json` (all 10 CP1 declarations, std3/safety PASS).
- `CHECKPOINT2.md`: literal Main `build/NegativePatchMain-001.json`, exact expanded consumer `build/NegativePatchConsumer-001.json`, selected actual producer `build/NegativePatchSelected-001.json`.
- Final gate `build/NegativeLocalAudit-001.json` and full log: all **49 owned declarations in 12 modules**, including 20 generated declarations and both audits, pass std3/safety. Private declarations are included in the scan (none occurred). Only `propext`, `Classical.choice`, and `Quot.sound` are allowed; axioms, unsafe, partial, and implementedBy declarations are rejected. Exact producer/consumer and C2 orientation/quotient API axiom checks pass.
- `FINAL_VERIFICATION.json`: successful current source/object/receipt pins for every owned module, exact all-owned inventory, unchanged freezes and freeze-before-proof ordering, all attempt snapshot/log/environment hashes, and all six exact supplier pins. `environment/verify_packet.py` reproduces these checks.

Official Lean 4.35.0 Release commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and executable hash are recorded in `environment/official435.json`. The own successful predecessor wrapper was copied unchanged. Live guards are 5 GiB RSS and 240 seconds per Lean process, plus finite heartbeats. The pinned naturality environment is retained consistently with new objects first and coherent C2 paths added.

There were 17 compiler attempts: 13 exit0, four failed. One early exit0 consumer receipt (`NegativeLocalConsumer-001.json`) overlapped an environment-file update and is explicitly excluded from accepted evidence; the stable `-002` repeat is used. All snapshots, logs, environment archives, receipts, and warnings remain. There are 12 coherent current successful module builds, no watchdog kills, and largest observed RSS 4,413,243,392 bytes. The successful linear bridge log has nonfatal linter warnings. `RUN_ACCOUNTING.json` records the bounded run.

## Honest remaining DAG

No assigned generic or literal local target remains open. This proves an **oriented local actual quotient index -1**, not an original Whitney framing correction or DET/Freedman completion.

The original successors remain:

1. Coherent whole-patch actual quotient coordinates and orientation transition to the actual local e2/e3 frame. C2's rational reading is not a global quotient chart where aCoeff=0.
2. Relative boundary-degree/excision in those genuine whole-patch coordinates.
3. An actual original adapted room and finite insertion preserving boundary parameters, sheets and outside/corner germs, with global separation and the new disk–sheet intersection tracked.
4. A new original collar matching the changed inward derivative; the old unchanged-collar equality cannot be reused.
5. Complete old/new canonical `actualFrontierLift` comparison on every physical frontier point, including corners, through genuine old/new tangent-quotient transport, followed by the actual signed integer difference.

The canonical `WholeBoundaryIntegerData.sigma_value` / `whole_extension_iff` obligations are unchanged. No arbitrary favorable section/theta is substituted. No full-boundary winding/excision or elimination of the original whole-boundary zero condition is claimed.

## Host handoff

`PROVENANCE.json` and `SUPPLIERS.json` record the exact named source/object/receipt inputs. C2 is used as coherent author-compiled evidence without claiming new peer acceptance. `HOST_COMMIT_FILES.txt` lists every handoff file; `MANIFEST.sha256` hashes them except its own bytes. Every file under `objects/` is local only and excluded from host commit.
