# CX-CODEX1-RELATIVE-CANCEL-ENDS — exact raw R proved

The frozen `nativeRelativeCancelModificationTarget` is proved unconditionally
by `NativeRelativeCancelModification.nativeRelativeCancelModificationTarget_holds`.
Main001 compiled with exit 0, using only `propext`, `Classical.choice`,
`Quot.sound`. There is no remaining temporary Core hypothesis.

The conclusion retains all original modification outputs and adds literal
`g' x = g x` for every point in
`range (bottom (U:Set P)) ∪ range (top (U:Set P))`, including points whose
original height is inside `(a,b)`. Its raw inputs are exactly the original
W/D/F/g/p/q/epsilon/C/K/G and an arbitrary supplied integral Flow Phi of the
same canonical field. No end equality, clearance, successful modification,
reach or new flow certificate is added to those inputs.

Target001 was compiled before proof work and its source remains unchanged:
SHA-256 `d3deb912abae0fd741da76c93f83e59cda5216ec72bdaaa9ea1e2442683c3837`.

## Proof and the necessary correction

The original interpolation does not itself fix unit-speed end heights.
Its bridge is `h + (L-2*h)*t/(s+t)`. For example, on the bulk where both
cutoffs vanish, `L=8,h=1,s=6,t=2` yields `5/2` rather than `2`.
Thus merely inserting the correct end transit times into the original
function would not prove the stronger target.

We use the original interpolation's actual unit-speed scalar profile
`H(u)=a+interpolation (b-a) h (b-u) (u-a)` inside the strip and `H(u)=u`
outside it. `NativeRelativeCancelScalar` proves H is globally smooth,
strictly increasing and surjective, with positive derivative. Its inverse
is smooth, fixes the outer height regions, and preserves the open strip.

The original same-Phi transit construction produces its existing function
`T.g`. The new function is `H.symm ∘ T.g` on the SAME original W.
`NativeRelativeCancelTransit` proves ModifiedWithin, MorseStrip and absence
of critical points for this function. Criticality equivalence is proved
directly from `mfderiv_comp` and the two inverse identities on arbitrary
cornered models; no Boundaryless assumption on W is used.

Main001 reconstructs the original SourceData/Transit using the existing
collar, smooth-flow and first-hit APIs. Its bottom/top inputs are supplied
by the already proved `NativeBottomFinal` theorems. It consumes the new
compiled physical-end height producer read-only: on each literal physical
end, the chosen bottom/top times equal `g(x)-a` and `b-g(x)`. Hence
`T.g(x)=H(g(x))`, and the calibrated function equals `g(x)` exactly. Points
outside the strip are fixed by ModifiedWithin directly.

## Exact original source citations

- [Original interpolation bridge and formula](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/CancelFunction.lean:79),
  [line derivative negativity](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/CancelFunction.lean:161),
  [original constructed modification](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/CancelFunction.lean:593).
- [Native interpolation](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_cancel_modification/source/NativeCancelInterpolation.lean:75),
  [native chosen times](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_cancel_modification/source/NativeCancelTimeCalculus.lean:65),
  [native T.g construction](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_cancel_modification/source/NativeCancelTimeCalculus.lean:411),
  [original native assembly](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_cancel_modification/source/NativeCancelModificationCore.lean:30).
- [Actual field equality on ends](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_field_assembly/source/NativeCancelFieldAssembly.lean:116),
  [actual carrier interiority](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_field_assembly/source/NativeCancelFieldAssembly.lean:122),
  [middle carrier interiority](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_middle_field/source/NativeMiddleField.lean:260).
- [Supplied Phi equals old flow on physical ends](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_cancel_physical_end_clearance/source/NativeCancelPhysicalEnds.lean:53),
  [unit-speed end height](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_cancel_physical_end_clearance/source/NativeCancelEndHeights.lean:63),
  [bottom hit time](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_cancel_physical_end_clearance/source/NativeCancelEndHeights.lean:86),
  [top hit time](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_cancel_physical_end_clearance/source/NativeCancelEndHeights.lean:99).
- [Already proved original bottom/top](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_bottom_assembly/source/NativeBottomFinal.lean:42).
  Matching source/object-bound receipts are NativeBottomFinal-004,
  NativeCancelPhysicalEnds-003 and NativeCancelEndHeights-002 in their
  respective read-only scopes; exact hashes are in PROVENANCE.json.

No original bottom/top, physical-end flow-agreement producer or DS203 fact
was reproved or modified. The physical-end clearance author completed both
needed real producers while this scope was developed; no conditional Final
or invented supplier is used.

## Compiler evidence

All paths below are relative to this scope. Each exit-0 receipt matches its
current source and object hash.

| Module | Compiler receipt |
|---|---|
| Frozen raw target | `build/NativeRelativeCancelModificationTarget-001.json` |
| Scalar calibration | `build/NativeRelativeCancelScalar-002.json` |
| Cornered transit calibration | `build/NativeRelativeCancelTransit-002.json` |
| Unconditional raw Main | `build/NativeRelativeCancelModification-001.json` |
| Exact raw and expanded physical-end consumers | `build/NativeRelativeCancelConsumers-001.json` |
| All-owned std3/safety gate | `build/AuditRelativeCancel-001.json` |

The expanded consumer spells out all original raw inputs and supplies both
literal bottom(P) and top(U) equalities, with explicit inside-strip clauses.

The gate checks **44 declarations in all six owned modules**, including six
private and 14 internal/generated declarations (overlapping categories),
plus its own declaration. All use only std3 axioms; none is an axiom, unsafe,
partial or implementedBy. `build/verification.json` records PASS after
checking all eight actual compiler attempts and their snapshots, logs,
environments, current source/object bindings, target freeze and complete
audit coverage. `PROVENANCE.json` records the official compiler and supplier
bindings. Every build was bounded to 240 seconds with official Lean 4.35.

Both failed attempts remain preserved. Scalar001 had elaboration errors.
Transit001 exposed a Boundaryless precondition in a reference scalar lemma;
Transit002 replaced that application with direct manifold chain rules.
No failure receipt or log was removed or changed into a success. Harmless
linter warnings remain in Scalar002's actual log.

Rebuild owned modules in the order in `environment/build_order.txt`, using
`python3 environment/build.py MODULE`, then run
`python3 environment/verify_receipts.py` and
`python3 environment/record_provenance.py`. Supplier objects are reused
read-only; their scopes are not rebuilt.

## Remaining scope

No mathematical gap remains for the exact frozen physical-end relative
modification Target. Coordinator commit is pending; no commit SHA is claimed.
All writes are in this new assigned scope. No Git, model dispatch,
integration edit, other-scope write, push, account/API/billing change, or
whole-project census was performed.

This is R support. Global handle selection, Whitney/DET, proper product and
the full Poincare theorem remain outside this task.
