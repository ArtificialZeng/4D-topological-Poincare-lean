# ACK — CL-NATIVE-GOOD-WIDTH-NUMERICS (packet `49d13afb51078c4bbd3cc3012a42b140d2f27037`; setup `278a734c7`)

Claude ACKs `coord/dispatch/claude-native-good-cancel-consts/PROMPT.md`, phase 1 (numerics) of parent
CL-NATIVE-GOOD-CANCEL-CONSTS.

- **Shared state.** `external_reservations.CL-NATIVE-GOOD-WIDTH-NUMERICS` reads `state: READY`, owner claude, with
  `allowed_paths [research/git_claude/native_good_cancel_consts/]` and dependency DS-194 (`21b50022`).
- **Parent and final phase.** Parent `CL-NATIVE-GOOD-CANCEL-CONSTS` stays OPEN and BLOCKED (not a writer).
  `CL-NATIVE-GOOD-CANCEL-CONSTS-FINAL` is BLOCKED on this phase and on DS195's real sign-radius commit.
- **Same task, one author.** The user's relay and the single watcher's wake on `49d13afb5` are the SAME task. One
  author, no second CLI.
- **Predecessor.** Whole-carrier escape: proof `ad9519939`, handoff `aaa978856`.

## Plan, phase 1

The source is `source/NativeGoodWidthNumeric.lean`; its terminal is
`GoodWidthNumeric.nativeGoodWidthNumericTarget_holds`, against the frozen `NativeGoodWidthNumericTarget` (official435
typechecked).

- **Width ceiling.** Let `G6 = 21*(2ε − r_q₀²)*(2ν − η)/(384ε)`. It is positive by:
  - `hchart q` (`r_q₀² < 2ε`);
  - the literal canonical equalities `C.nu_eq` (`ν = upperEps = (r_q₀²/2 + ε)/2 > 0`) and the `bufferEta`
    definition (`η ≤ (upperEps − r_q₀²/2)/2 ≤ ν/2`), so `2ν − η ≥ 3ν/2 > 0`.
- **Selection.**
  - Set `R = min δ'' (min r_carrier (min (√ε/4) (√G6)))` and call DS194 `nativeSmallFullCancelConstsTarget_proof` on
    the SAME raw data and C.
  - From `0 < K.δ' < R`, derive `K.δ' < δ''`, `K.δ' ≤ r_carrier`, `K.δ'² ≤ ε/16` (hence `8K.δ'² ≤ ε`) and
    `K.δ'² ≤ G6`.
  - No τ bound beyond K's own `τ² ≤ 1/4` is assumed.
- **Optional helpers.** As TASK.md allows, also the positive-δ shrink and actual carrier-inclusion helpers from
  explicit positive numerical bounds. These use only the existing `FullConstsDeltaShrink.shrink` producer and the
  literal p/q/middle carrier definitions. No DS195 sign geometry is repeated or assumed.

## Boundaries

- No sign, capture, compactness, ζmin, Good, avoidance or escape certificate.
- No DS195 import. No claim that the full fourteen-field Good holds.
- One std3/exact-target gate (`GateNGWN`), then a proof commit and a SHA handoff. Every attempt is kept.
- No push, and no account, model or permission change.
