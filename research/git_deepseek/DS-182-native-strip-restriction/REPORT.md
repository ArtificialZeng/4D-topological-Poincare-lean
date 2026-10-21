# DS-182 native strip restriction — same actual field and same actual flow

Mathematical author: DeepSeek (existing provider/account; branch `agent/deepseek-4`).
Exclusive scope only. No imported mathematical source was edited and no commit was
issued by the agent.

## What is actually proved

Module: `NativeStripRestriction`
Namespace: `Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets`

- `exists_native_restrict` is the target-shaped producer.  Its binders are exactly
  the binders of the snapshotted target: an actual old strip
  `D : GradientLikeStrip fiveModel g a b crit`, an actual old all-real-time flow
  `F : RelativeGradientFlow D`, `a ≤ a'`, `b' ≤ b`, an arbitrary finite subset
  `crit'` with `crit' ⊆ crit`, the omitted-small-ball hypothesis
  `hother`, radii `Rn R'n rmn` with the target's inequalities, the window
  inclusion `hinStrip`, and the omitted-critical-point hypothesis `hnotcrit`.
  It returns actual `D' : GradientLikeStrip fiveModel g a' b' crit'` and actual
  `F' : RelativeGradientFlow D'` together with the chart/`rm`/`V`/`flow`
  equalities required by the target.
- `nativeRestrictionTarget_proof` is stated with exactly the unchanged target
  proposition as its type:
  ```lean
  nativeRestrictionTarget (P := P) (U := U) (g := g) (a := a) (b := b) (crit := crit)
  ```
  so it proves the complete binder/result snapshot of `source/Target.lean`
  without specialization or strengthening.  `source/Target.lean` is unchanged
  (`sha256 c46ac96ee9cd99d12c88dba1803cef47d4ee6c7a748ebf61cf51cd92cf920238`).

No `Boundaryless` assumption, no desired `D'/F'`, and no two-critical-point
isolation premise is assumed.  The only inputs are the target's own hypotheses.

## Constructor correspondence

The `D'` construction is the direct port of the reference
`GradientLikeStrip.exists_restrict`
(`.../Topology/Morse/Cancellation/Setup/Isolate.lean:1297–1353`), and only that
structural constructor was ported:

- `V`, `smooth`, `compact`, `rate` are literally `D`'s fields;
- for `r ∈ crit'` the new chart keeps `D.chart r (hsub r hr)`'s `k`, `hk`,
  `hkidx`, `χ`, `r₀`, `hr₀`, `hχ0`, and sets `R := Rn r hr`,
  `R' := R'n r hr`; the new `hr₀R`, `hRR'`, `hball`, `hsrc`, `hnorm`, `hχ`,
  `hχsymm` are obtained from the old fields and `hRn`, `hR'n` exactly as in the
  reference;
- `disjoint` is the old disjointness restricted by
  `Metric.ball_subset_ball`; `inStrip` is `hinStrip`; `rm := rmn`; `model` uses
  `rmn ≤ D.rm`; `unit` uses the old unit plus `hother` on the omitted charts;
  `neg` uses the old negativity plus `hnotcrit` outside `crit'`.

Because the structure is built with `V := D.V`, the new field is definitionally
the old one, and the theorem proves `∀ x, D'.V x = D.V x` by `rfl`.  The new flow
is built from the very same function:
```lean
F' := { flow := F.flow, initial := F.initial, integral := F.integral, ... }
```
All fields typecheck against `D'.V` by definitional equality; no appeal to flow
uniqueness is needed.  The output equality `∀ x t, F'.flow t x = F.flow t x` is
`rfl`.  Thus the actual all-real-time flow is identical, not merely conjugate or
equal up to a uniqueness argument.

The port does not use the reference's unused `[I.Boundaryless]` section variable
and does not import or recompile `Isolate.lean`; it imports only `Target`, whose
context already supplies `NativeRelativeGradientFlow`.

## Audit

`source/Audit.lean` imports `NativeStripRestriction` and runs one owned-module/
owned-namespace safety gate.  For every declaration belonging to module
`NativeStripRestriction` it:

- rejects axiom declarations, unsafe/partial declarations, and `implementedBy` use;
- requires the collected axiom set to be contained in
  `{propext, Classical.choice, Quot.sound}`;
- requires the public declarations to live under the owned namespace
  `Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets`, counts the
  private local instance separately, and requires the producer and exact-target
  theorem to be present;
- prints `#print axioms` for both theorems.

Observed output:

```
AUDIT  ...exists_native_restrict  false false #[propext, Classical.choice, Quot.sound]
AUDIT  ...nativeRestrictionTarget_proof false false #[propext, Classical.choice, Quot.sound]
MODULE NativeStripRestriction 3
COUNT  3
STD3   #[propext, Classical.choice, Quot.sound]
```

Both `#print axioms` lines report exactly
`[propext, Classical.choice, Quot.sound]`.  No `sorry`/`sorryAx` occurs in any
source or build log.

## Build receipts

All actual Lean sources in `source/` were compiled with the packet's official
Lean 4.35.0 build helper, and all three modules have exit code 0 receipts whose
recorded source hashes equal the current sources:

- `build/Target-001.json` (unchanged target snapshot; sha256
  `c46ac96e…920238`);
- `build/NativeStripRestriction-001.json` (main; sha256
  `7a513224…2afe1e`);
- `build/Audit-002.json` (audit; sha256 `73ea9b6e…f2be`).

No failed probe files were left; there are no extra `.lean` files beyond the
three listed and compiled sources.

## Exact hypotheses as used

For each `r ∈ crit'`, the producer consumes the target's own hypotheses:

- `4 * (D.chart r (hsub r hr)).r₀ < Rn r hr ≤ (D.chart r (hsub r hr)).R`;
- `Rn r hr < R'n r hr ≤ (D.chart r (hsub r hr)).R'`;
- `2 * (D.chart r (hsub r hr)).r₀ < rmn r hr ≤ D.rm r (hsub r hr)` and
  `rmn r hr ≤ Rn r hr`;
- `(D.chart r (hsub r hr)).χ '' Metric.ball 0 (R'n r hr) ⊆ g ⁻¹' Ioo a' b'`;
- for omitted `r ∉ crit'`, the small ball
  `(D.chart r hr).χ '' {z | morseNorm 5 z < (D.chart r hr).r₀}` is disjoint
  from the new window `g ⁻¹' Icc a' b'`;
- every point in `g ⁻¹' Icc a' b'` outside `crit'` is outside `crit`.

No additional positivity, Boundaryless, two-critical, or flow-uniqueness
hypothesis is added.

## Unresolved / not claimed

This task closes only the actual arbitrary finite-subset strip restriction with
the identical actual flow.  It does **not** select the concrete radii or prove
the applicability/isolation wrappers (owned by Codex), does not prove the finite
value-level bands (owned by Claude), and does not prove Whitney disk, DET, 2-3
cancellation, product, or the original Freedman topological Poincaré theorem,
which remains incomplete.  Any use of the producer must supply the target's
honest radii/window/omitted-small-ball hypotheses for the actual geometric data.

## Root completion after the bounded author process stopped

The author completed main001 and Audit002, then edited the first declaration's
unneeded T2Space binder after producing the manifest. STEP_LIMIT stopped before
the second declaration and recompilation; the guarded host correctly refused
the stale source hashes. The previous manifest and exact step40 WIP are preserved
in READY_BEFORE_STEP40_SOURCE_CHANGE.json and build/*step40-uncompiled.lean.txt.
After verifying writer/runner termination, Codex added the matching omit before
the second declaration (no proof-body changes) and actually compiled main002
and Audit003 on official4.35, both exit0; the all3/std3/safety checks passed.
These new receipts supersede the source hashes/build numbers above. The genuine
constructor proof remains DeepSeek's; only declaration cleanup/build/handoff
recovery is Codex's. This is author-compiled development, not milestone semantic
acceptance or original-theorem completion.

## Unique specification module transport (Codex integration repair)

A real combined-supplier import exposed that root had dispatched both DS182
and Claude value-bands using the module basename Target. Lean therefore loaded
only one of the two different specifications, leaving the other's target
constant unavailable. This was root's dispatch packaging error, not a mathematical
proof defect. The exact unchanged DS specification is now source/DS182RestrictionTarget.lean;
the producer import alone was renamed. Old Target objects are preserved outside
LEAN_PATH in legacy_objects, all old source bytes remain in Git117b9b39, and
the previous manifest is retained. Fresh unique-target/main/audit compilations
all passed; no proof-body change, new axiom, or new mathematical credit.
