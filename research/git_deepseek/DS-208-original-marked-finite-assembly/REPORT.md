# DS-208 — Original Marked Finite Assembly

Status: `AUTHOR_COMPILED_EXACT_STD3_SAFETY`; `finalize.py` PASS (27 manifest files,
limit 64); ready for the host's exact-manifest commit.  This is not a claim that
the original Poincaré conjecture has been formalized.

## Frozen inputs

- Frozen target: `OriginalMarkedFiniteTarget.lean`, sha256
  `f810c060db739998ccf8396595b4d9cdfa0b67f12f2ea1e363b53553fd014c07`.
- Frozen target receipt: `build/OriginalMarkedFiniteTarget-001.json`, sha256
  `3662fbcb49ee5af2f9e1642a483b93b2d59029b4165ccd718aa16a552dfb5a20`;
  official Lean 4.35 exit code 0.
- Frozen environment: sha256
  `03a88a016266f27f90560e8f8c0d4ac18f109261e9aa372d0094579e2e581ece`.
- Preparation commit `0e8c438db2af598db314ce353d43cc8d9b9a6059`.
- Pinned supplier sources/objects/receipts were re-hashed during this task and
  all match `SUPPLIER_PINS.json`:
  - `WholeFiniteOuterCore` @ `f04999550e5fd2827adee62353af54b5a5968565`
  - `OriginalOutsideBase` @ `8f8ad1c838d3ab913e1600fdf07b0bafe83e7331`
  - `TwoRadiusBoundary` @ `72603aad01884b250bde1a4d5f745867aa92deae`
  - `OutsideTransport` @ `45502178f0e58321a66016022b0021566f539ab4`

## What was proved

`OriginalMarkedFinite.lean` defines
`Poincare4D.ActualOriginalMarkedFinite.originalMarkedFiniteTarget_holds :
originalMarkedFiniteTarget` for the literal frozen target: same native `X`,
same original `d`, `P` over the literal `complexLens`, same original `G`,
`n`, `κ`, `a`, `r`, `ha`, `hr`, `hra`, the actual supplied source
homeomorphism `h` with its lower/upper branch laws and reflected-room law, and
the same selected `e`, `he`, `sign`, `R`.

The proof internally constructs the two groups that the previous whole marked
comparison took as caller data:

1. It obtains one `ψ : ℂ ≃ₜ ℂ` from
   `Poincare4D.TwoRadiusRadial.exists_original_plumbing_radial_with_boundary`
   with `ψ 0 = 0`, both closed-ball images at radii `1/4` and `1/8`, commuting
   with conjugation, the inner linear law on `‖z‖ ≤ r/2`, and the full outer
   sphere law at `‖z‖ = a`.
2. It defines the genuine `χ := Poincare4D.ActualOriginalOutsideTransport.reflected ψ`,
   i.e. `χ z = ψ (star z)`, and derives for the frozen output:
   - `χ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius`;
   - `χ '' closedBall 0 (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius`;
   - `χ 0 = 0`;
   - `∀ z, χ (Complex.conjCLE z) = Complex.conjCLE (χ z)`;
   - `∀ z, ‖z‖ ≤ r/2 → χ z = (normalRadius/(r/2)) • star z`;
   - `∀ z, ‖z‖ = a → χ z = (portRadius/a) • star z`.
   Here `GlobalSelfPlumbing.portRadius` and `normalRadius` are the frozen
   reducible `1/4` and `1/8`.
3. Under the same `h` and reflected-room law it consumes only the second
   conjunct of
   `Poincare4D.ActualOriginalOutsideBase.actualOutsideBaseTarget_holds`
   (`8f8ad1c8…`, Main005) to obtain the original outside base
   `B : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n` with
   `∀ z, ↑(B z) = ↑(h ↑z)`.  It does not re-prove that theorem.
4. It gives exactly these `h`/branch/`e`/`B`/`χ`/radial/reflected-room/`sign`/`R`
   inputs to
   `Poincare4D.ActualWholeFiniteOuterMark.wholeFiniteOuterTarget_holds`
   (`f0499955…`) and receives the actual `O`, `T`, `L`, `C`, the complete trace
   coordinates, and the outer marking identity for every `θ : Circle` and every
   closed normal `w : closedBall 0 (r/2)`.
5. It converts the first component of `O` from `B p.1` to `h p.1.val` using the
   internally produced pointwise `B` law, yielding the frozen target's exact
   component equation.  The cut/realization maps and `C` are not replaced.

No desired full equivalence, no outer-mark equation and no coordinate-existence
certificate are supplied as hypotheses; the only geometry input is the genuine
explicit `h` (with its branch and reflected-room laws), whose producer is
upstream C4.

`OriginalMarkedFiniteConsumers.lean` restates the entire literal forall telescope
and output of the frozen target as
`Poincare4D.ActualOriginalMarkedFinite.originalMarkedFiniteTarget_expanded`, with
the body calling the actual main theorem.  It is a fully spelled-out consumer
type, not a bare alias.  Both `#print axioms` commands are included; the main
module also prints the main theorem's axioms.

## Exact compile and audit outputs

Commands run, in order, with the frozen flat wrapper:

| module | receipt | exit | raw exit | watchdog | peak RSS (bytes) |
|---|---|---|---:|---:|---|---:|
| `OriginalMarkedFinite` | `build/OriginalMarkedFinite-001.json` | 0 | 0 | none | 4138516480 |
| `OriginalMarkedFiniteConsumers` | `build/OriginalMarkedFiniteConsumers-001.json` | 0 | 0 | none | 4132438016 |
| `AuditOriginalMarkedFinite` | `build/AuditOriginalMarkedFinite-001.json` | 0 | 0 | none | 4444766208 |

Compiled source and object hashes:

- `OriginalMarkedFinite.lean`:
  `9c20fbe0b58f47af79fdf70586e6225f1e39db0880519632238da50a5dee7f76`;
  `objects/OriginalMarkedFinite.olean`:
  `b632752d8beef2cd85271c89697712ad69a9b94c97095df84b0b45af3b17e3d0`.
- `OriginalMarkedFiniteConsumers.lean`:
  `131ac6a1875c8ede51a6a0a5e52a31fd719d987fe2b706ef46b8c0733d5ae3f9`;
  `objects/OriginalMarkedFiniteConsumers.olean`:
  `326e721a44125ff82a6215bfb7ff7b79271fea6a1f1f945610c978c8c8badd7d`.
- `AuditOriginalMarkedFinite.lean`:
  `6fbdeaed9450564215a85740e392a6d8dc1b2ea9fb14fea2aea0220d1237b572`;
  `objects/AuditOriginalMarkedFinite.olean`:
  `d962732917aee57f3f0e6b5f1cddd7725d066e8295c7f34bdffcfefa9208d593`.

Audit log `build/AuditOriginalMarkedFinite-001.log` reports:

```
AUDIT	OriginalMarkedFiniteTarget	Poincare4D.ActualOriginalMarkedFinite.originalMarkedFiniteTarget	false	false	#[propext, Classical.choice, Quot.sound]
AUDIT	OriginalMarkedFiniteConsumers	Poincare4D.ActualOriginalMarkedFinite.originalMarkedFiniteTarget_expanded	false	false	#[propext, Classical.choice, Quot.sound]
AUDIT	OriginalMarkedFinite	Poincare4D.ActualOriginalMarkedFinite.originalMarkedFiniteTarget_holds	false	false	#[propext, Classical.choice, Quot.sound]
AUDIT	OriginalMarkedFiniteTarget	Poincare4D.ActualOriginalMarkedFinite.originalMarkedFiniteTarget._proof_2	false	true	#[propext]
AUDIT	OriginalMarkedFiniteTarget	Poincare4D.ActualOriginalMarkedFinite.originalMarkedFiniteTarget._proof_1	false	true	#[propext]
AUDIT	OriginalMarkedFiniteTarget	Poincare4D.ActualOriginalMarkedFinite.originalMarkedFiniteTarget._proof_3	false	true	#[propext, Classical.choice, Quot.sound]
MODULE	OriginalMarkedFiniteTarget	4
MODULE	OriginalMarkedFinite	1
MODULE	OriginalMarkedFiniteConsumers	1
COUNT	6
EXACT_FROZEN_MAIN_AND_EXPANDED_TYPES_PASS
UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS
AUDIT_ZERO_DECLARATIONS
```

Both the main and expanded theorems depend only on
`[propext, Classical.choice, Quot.sound]`.  The three generated
`originalMarkedFiniteTarget._proof_*` constants belong to the frozen target
itself; they are generated proof auxiliaries of the frozen declaration and
remain inside the standard-three safety gate.

The consumer compile has five `unused variable` linter warnings for the
literal frozen telescope binders `hr`, `hra`, `hl`, `hu`, `he`.  They are
warnings only: exit code 0, no `sorry`, no unexpected axiom.  All other
receipts have zero warnings.

## Residuals and honest limits

- This task does not construct `h`.  The explicit original-source
  homeomorphism and its lower/upper branch and reflected-room laws are a
  genuine input; the actual producer remains upstream C4.
- This task does not prove infinite Casson standardness, DET, or the original
  Poincaré conjecture.  `formal_original_poincare_complete` is false and human
  semantic review is `NOT_REVIEWED`.
- Scheduler dependency lists are empty because these are immutable inherited
  compiled baselines, not Engine acceptance manifests.  The mathematical
  dependencies are the four pinned suppliers above and are real.
- The manifest has 27 files (limit 64).  No failed attempt was deleted; only
  successful current receipts exist for the four accepted modules.  Compiled
  objects are local-only and excluded by `finalize.py`.
- No scratch `.lean` source exists under the scope; exactly the four accepted
  modules (`OriginalMarkedFiniteTarget`, `OriginalMarkedFinite`,
  `OriginalMarkedFiniteConsumers`, `AuditOriginalMarkedFinite`) are the only
  `.lean` files in the scope.
- `finalize.py` produced `FINAL_VERIFICATION.json` and
  `READY_FOR_COMMIT.json` with status
  `AUTHOR_COMPILED_EXACT_STD3_SAFETY`, `all_owned = 6`,
  `audit_owned_declarations = 0`, `private_count = 0`,
  `internal_generated_count = 3`, and `accepted_receipt_warning_count = 5`.
