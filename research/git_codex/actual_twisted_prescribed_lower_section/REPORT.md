# SAME prescribed lower section after native boundary twist — author complete

Contract `8d3ade286cdcbc848bb5ffa9111119fdd27904e5`. All work is in this new exclusive scope. No Git, new models, UI, foreign writes, dependency rebuilds, or pushes. No new commit SHA is claimed; the coordinator commits the packet.

## Exact proved outputs

Namespace `Poincare4D.ActualTwistedPrescribedLowerSection`.

Both unchanged frozen targets are proved:

- `nativeDifferentialTarget_holds`: genuine native differential, smoothness, and immersion for BOTH signs on the actual preimage of the room chart source.
- `twistedPrescribedLowerTarget_holds`: internally selected SAME τ, literal positive geometry at that τ, and the actual canonical lower vector's nonzero class in BOTH twisted native normal quotients, for every stated bottom point in the fitting window.

`modelPatch false` is exactly the sealed `completePatch`; `modelPatch true` is exactly sealed `Fplus`. The affine map is exactly `[1/2+eps*(x0-tau),eps*x1,eps*x2,eps*x3]`. The native disk is exactly `room.chart ∘ affine eps tau ∘ modelPatch sign`. The selected τ is taken from the completed positive constructor, which already selects its τ from the negative patch producer. No replacement γ, canonical normal, favorable free frame, global reading, or desired obstruction is supplied or selected.

The authorized explicit geometric input is the immutable `NativeRoom A E W F N B` TYPE, retaining the SAME original A/γL/γR/E/W/F/N/B. The target does not assert that this room has been constructed. Positive eps and the exact stated bottom fitting window are the other inputs; global fitting is not assumed or proved here.

## Genuine native differential

The source model is explicitly `patchPlaneModel = modelWithCornersSelf R (R×R)`; the room source model is `modelWithCornersSelf R Four`; the original target is JFour on X. `vector_mfderiv` proves the normed-model/native mfderiv-to-fderiv identity from the actual Mathlib theorem. No false native instance or boundarylessness assumption on X is introduced.

`affine_hasFDerivAt` / `affine_fderiv` prove the exact derivative `eps • id`. `scaleEquiv` is the genuine continuous linear equivalence for eps≠0. Both signed patch smoothness/rank/bottom facts consume the sealed original APIs.

`chart_derivative_injective` derives chart derivative injectivity from its actual smooth inverse: the inverse composes to identity on the OPEN source, the neighborhood identity has identity derivative, and the native chain rule gives a left inverse. There is no successful derivative-injectivity premise. Native smoothness and the exact chain rule then give

`Dnative = Dchart(Aeps(Fsign(q))) ∘ (eps • id) ∘ Dmodel(q)`.

The eps factor remains in the theorem and proof. Native immersion follows from the actual chart injectivity, scaling equivalence and signed model derivative injectivity. `actual_patch_source_open` proves openness of the literal preimage domain.

## SAME prescribed vector and literal fibers

`negative_bottom_class` and `model_bottom_class` prove that the actual model [e1] class is nonzero on the entire bottom for both signs, using the sealed actual quotient/reflection APIs. `OldCollarQuotient`, `ModelPatchQuotient`, and `NewPatchQuotient` are explicitly distinct objects.

`bottom_source` derives the necessary axis source membership from the exact given fitting inequality and `room.source_box`. A hypothetical native range witness for `Dchart(e1)` would, by chart derivative injectivity and the retained eps factor, give `Dmodel(eps • v)=e1`. This contradicts the actual model class theorem. The scalar is handled by linearity, not silently removed.

`prescribed_lower_bottom` uses the literal `room.canonical_lift`. The affine-bottom equality and the room's physical equality identify the bottom image with `normalSlice O T a (gammaL t)`, where t=1/2+eps*(u-tau). The helpers `fiber_trans`, `chart_vector_transport`, and `fiber_symm_cancel` retain the actual equality transport of the varying native tangent fibers. The output is exactly the SAME `lowerNativeLift O T a gammaL room.sphere.normal t`, transported into the tangent fiber of the actual signed twisted disk, with nonzero class in its literal mfderiv-range quotient. No old/new quotient identification or unchanged-collar equality is asserted.

This packet supplies the requested pointwise canonical class and the smooth actual patch. It does not construct a new globally pasted Whitney boundary section or a new whole collar.

## Frozen targets, consumers, and receipts

- `TARGET_FREEZE.json`: both raw targets frozen from successful `build/TwistedLowerTarget-002.json` before every Core attempt. The source is unchanged. The initial `-001` missing CrossProduct object failure is preserved; prioritizing the NativeRoom target's coherent archived import view resolved it without a supplier rebuild.
- `CHECKPOINT1.md`: affine/native differential and both signed model class checkpoint.
- `CHECKPOINT2.md`: exact native prescribed-vector transport and complete selected producer checkpoint.
- `build/TwistedNativeDifferential-002.json`: exact native differential target, exit0.
- `build/TwistedNativeBottom-003.json`: exact canonical vector and nonzero new quotient class, exit0.
- `build/TwistedLowerMain-001.json`: unchanged full target, internally selected SAME τ, exit0.
- `build/TwistedLowerConsumer-001.json`: both fully expanded original-data/NativeRoom consumers, exit0.
- `build/TwistedLowerAudit-001.json` and full log: **62 owned declarations across all 8 modules**, including 20 generated declarations and the current audit, pass std3/safety. Private declarations are included in the scan (none occurred). Only propext/Classical.choice/Quot.sound are permitted; axioms, unsafe, partial and implementedBy declarations are rejected. All fourteen exact producer/consumer axiom checks pass.
- `FINAL_VERIFICATION.json`: current source/object/successful-receipt pins, full owned module inventory, unchanged freeze-before-Core, all snapshots/logs/environment hashes, and 13 coherent existing supplier source/object/receipt pins PASS. `environment/verify_packet.py` reproduces it.

Official Lean 4.35.0 Release commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` is pinned with its executable hash in `environment/official435.json`. The successful preceding wrapper was copied unchanged, with live 5 GiB RSS / 240-second per-process guards and finite heartbeats. There were 14 attempts: 8 successful, 6 failed, all preserved; no watchdog kills or within-attempt environment changes. Largest observed RSS was 4,435,542,016 bytes. Nonfatal linter warnings remain in successful logs. `RUN_ACCOUNTING.json` records the bounded 1800-second run.

## Honest remaining DAG

No assigned raw-target gap remains, relative to the explicitly authorized NativeRoom and fitting-window inputs. This is not an original A-only room/insertion producer.

C2's NativeRoom inhabitance and C4's concrete both-sign fitting/source containment remain separate upstream tasks. Actual global disk insertion and separation, a new whole original collar, complete old/new canonical actualFrontierLift comparison including every physical corner through genuine quotient transport, the full boundary degree/integer difference, and iteration/DET/cancellation remain open. Independent DS209 radial/excision and DS210 scalar gauge work are not duplicated. No prescribed full-boundary integer zero or full Freedman theorem is claimed.

## Host handoff

`PROVENANCE.json`, `SUPPLIER_PINS.json`, and `DIRECT_SUPPLIER_PINS.json` record the exact route and read-only inputs. No mutable native-room/fitting proof source was read. `HOST_COMMIT_FILES.txt` lists every handoff file and `MANIFEST.sha256` hashes them except its own bytes. All `objects/` files are local only and excluded from host commit.
