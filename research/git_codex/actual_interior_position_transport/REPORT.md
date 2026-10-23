# Actual interior position transport: recorded author result

Author-verified candidate. The existing final seven modules have matching current source, snapshot, object, environment and successful build receipts. The recorded audit passes ALL11/std3/safety, private 0, generated 0, with zero warnings in all final builds. This administrative host seal performs no new Lean build, mathematical source edit or independent semantic review.

## Exact result

Namespace: `Poincare4D.ActualInteriorPositionTransport`.

`startDataTransportTarget_holds` lifts the existing original `StartData` through an actual injective local diffeomorphism e from the working region to the original manifold. It uses the given smooth lifted sphere f', its exact pointwise composition equality with f, the actual disk equality germ, and disk differentiability at the point. It constructs the new parameter as f' composed with the inverse of the original source chart, proves its regularity and tangent complement, and preserves the very same chart and whole-source uniqueness.

`exitDataTransportTarget_holds` similarly lifts original `ExitData`. It retains the exact source chart and the original `boundaryCurve q` clock; the lifted boundary equality follows on an actual neighborhood of time zero from the two ambient equality germs and injectivity of e. The original transverse exit direction and whole-source uniqueness are preserved.

`injectivePositionTransportTarget_holds` transports the entire existing `Position` of the injective original sphere. Smoothness of the actual lifted map and exact disk germs are explicit inputs. It proves immersion, derives properness from the proper composite through the continuous injective e, preserves the exact interior hit set and its finiteness, and internally supplies the lifted StartData/ExitData using the previous theorems. The normal exceptional set is empty because the original sphere is genuinely injective. No successful lifted Position, normal data, StartData or ExitData is added as a premise.

The Core derivative lemma explicitly accounts for native tangent-space casts at equal basepoints and proves the derivative composition identity from the actual disk germ. The original source chart formula is proved on its genuine target neighborhood.

The exact raw exports are `actual_start_data_transport`, `actual_exit_data_transport`, and `actual_injective_position_transport`. The recorded Lean audit checks each raw type against its named target theorem. The original Target file's frozen hash remains unchanged.

## Assumptions and scope

The original Position/endpoint data, genuine injective local diffeomorphism, smooth lifted sphere, exact ambient composition equality, disk germs, and required disk derivatives remain explicit. For the full Position theorem the original sphere is injective, q lies on the unit sphere and avoids F, and all relevant closed-disk germs/derivatives are supplied. This is the transport used by the parent's actual original-sphere/round-disk assembly, rather than an unconditional existence theorem for those inputs.

No new Boundaryless or SecondCountable assumption is placed on the original ambient manifold. This scope does not construct a clearing homotopy or prove embedding, isotopy, DET, Casson or the original Freedman/Poincare theorem. Those are not inferred from local chart transport.

## Evidence and preserved attempts

Final successful receipts are InteriorPositionTarget001, InteriorPositionCore004, InteriorStartTransport003, InteriorExitTransport002, InteriorPositionMain002, InteriorPositionRaw001 and AuditInteriorPositionTransport001. The final local dependencies were built in order. Earlier successful Start/Exit/Main receipts are retained but are not selected in place of the later final-chain receipts.

Two failed Core attempts remain intact: Core001 hit a rewrite mismatch between the partial-diffeomorphism coercion and its partial-equivalence coercion; Core003 placed `omit` after a documentation comment and failed parsing. Core002 compiled with one unused-section-variable warning; the final Core004 is warning-free. TransportProbe001 succeeded as a diagnostic API probe and remains unchanged under source/, but no production module imports it and it is not counted among the eleven exported owned declarations.

All original JSON receipts, source snapshots and log files remain unchanged. Logs also have byte-for-byte tracked `.output.txt` copies. `verify_recorded_evidence.py` checks these bytes, the final current modules, unchanged freeze, direct supplier pins and local build order without invoking Lean. `SOURCE_PINS.json` records the actual resolved NativeRoundPositionMain source/object/success receipt and LocalDiffeomorph.Open reference source/object; it does not invent a new reference module receipt or perform a dependency-bank audit.

The host commit is limited to this scope's exact manifest. Other root scopes and integration are untouched; no public push is performed. Independent semantic acceptance remains pending.
