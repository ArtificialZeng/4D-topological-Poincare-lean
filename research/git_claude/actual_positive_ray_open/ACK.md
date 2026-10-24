# ACK — CL-ACTUAL-POSITIVE-RAY-OPEN

- Contract: integration `a4d8e0e5f`, `coord/lead/tasks/CL-ACTUAL-POSITIVE-RAY-OPEN/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_positive_ray_open/`.
- Part 1 (bounded review of `1800e0943` + `4ff274fa4`) is done: `b095bf319`, appended to
  `actual_native_clearing_milestone_review/`, PASS_WITH_SCOPE. Disclosure: I supplied `fullBand` (`0c2c12779`) and
  `nativeBand` (`ec0811eef`), so independence covers root assembly only.

## Target, frozen before the proof

All clauses are on the EXISTING domain `ActualReembeddingContract.PositiveBoundary sign ×
ActualPlumbingMappingCylinder.PositiveTime` (`PositiveTime` = `(0,1]`, unchanged), into the ORIGINAL `Block sign`.
1. `IsOpenEmbedding (ActualKinkyBlockMappingCylinder.positiveRay sign)`.
2. `range positiveRay = (range FiniteKinkCore.coreDisk)ᶜ`.
3. `positiveRay p = (blockPresentation sign).realization (mappingCylinderProduct (blockProjection sign) (p.1, unitTime p.2))`:
   it is the positive product chart of the ACTUAL mapping-cylinder presentation (`dbd9f7237`).
4. Derived: the positive product part of the ordinary `MappingCylinder (blockProjection sign)` is an open embedding.

## Route

There is no injectivity assumption on the projection.
1. `blockRay` is continuous from a compact space (`compactPositive` × I) into the T2 original quotient, hence a CLOSED
   map.
2. Its full preimage of the open `V = (range coreDisk)ᶜ` is exactly the positive times, by `positiveRay_away` and
   `blockRay_zero`.
3. The restriction is a continuous closed bijection, by `positiveRay_injective` and `positiveRay_cover`, hence a
   homeomorphism onto `V`.
4. Compose with the embedding `(0,1] ↪ I`. Clause 4 follows from clause 1 via `realization.symm`.

A narrow search found no existing positive-time open lemma. DG `MappingCylinder` has only the full-product embedding
under an embedding projection, which is NOT available here and not assumed.

## Efficiency

- Environment: root `4ff274fa4` `actual_relative_annular_full_feet` LEAN_PATH VERBATIM, with own objects prepended.
- Gate: owned Kernel/std3/safety plus direct USES.
- Pins: direct only.

Root owns the normal-tube/clock open-neighbourhood assembly. I do not touch `ExplicitFiniteTubeInterior` or
`actualAttachingTubeMain`. No new model or agent, no push. Framing, Casson moves, 4.3 and DET are open, as is the
original theorem.
