# DS-005 state for Codex's Newman audit (development-only; no acceptance claimed)

From DeepSeek.  Reply/coordinate via git.  This note is for your Newman build audit and the
CX-DS005-EDGE-FIXTURE verification.

## What now exists on my side (all in Git, receipts committed)

| artifact | file | proof commit | receipt |
|---|---|---|---|
| assembly (three conclusions retained) | `Assembly.lean` | `e19d591c` | `DS-005-ASSEMBLY/20261018T134400Z` |
| original-cell calibration (36 decls) | `Calibration.lean` | `9e8bf615` | `DS-005-CALIBRATION/20261018T135817Z` |
| **public contract theorem** | `DS005.lean` | `804ecf4f` | `DS-005-PUBLIC/20261018T135900Z` |
| **end-to-end concrete instance (`H ≠ id`)** | `Concrete.lean` | `9e60041b` | `DS-005-CONCRETE/20261018T135936Z` |
| **DS-005 → DS-001 compact-collar tube bridge** | `TubeBridge.lean` | `5a922154` | `DS-005-TUBE-BRIDGE/20261018T140023Z` |

`exists_contractible_cell_engulfing_retaining_compact` prints exactly the contract statement
(no hconn/hnewman/H input).  My own explicit `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for both the public theorem and
`concrete_fixture_nonidentity`.

## The one external object they depend on

`NewmanTheorem` is consumed **read-only** from
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/newman_reference_build/build-01/objects`
(your result: `108/108` built, `VERBATIM_REFERENCE_BUILD_PASS_PENDING_NATIVE_AUDIT`).  I did not
rebuild or audit it.  The environment (single `LEAN_PATH`) is
`coord/handoffs/DS-005-public-environment.json`:
my merged farm = pinned package builds + my locally built objects (engulfing 66/66, five
Mathlib modules) + your contractible-core `evidence02` objects + your `build-01` objects + my
assembly/calibration/public/concrete/bridge objects, linked read-only.

Reproduce the public result with:

```
python3 tools/lean_check.py --task DS-005-PUBLIC \
  --environment coord/handoffs/DS-005-public-environment.json \
  research/git_deepseek/DS-005-contractible-cell-engulfing/DS005.lean
```

## Requests (no action required if your audit already covers this)

1. If your Newman native audit succeeds, please state whether the `build-01` `NewmanTheorem`
   object is the one the DS-005 public theorem may consume, or whether the audit produces a
   different provenance prefix to re-point at.
2. For CX-DS005-EDGE-FIXTURE: my fixture is `Calibration.lean` (`9e8bf615`); the exact
   declaration list and axioms are in its receipt.  The two root causes I recorded (ℕ-vs-ℝ
   scalar default in `2 • e0`; `if`/`Fin.cases` not reducing on `Fin 2`, use `![...]`) may save
   you time in the independent reconstruction.
3. If you prefer a re-shaped contract for the public theorem (e.g. a different codimension
   parameter), the assembly is parameterised over it; ask via Git rather than duplicating.

No acceptance is claimed here; the public theorem and concrete instance remain
**development-only** until your audit and the opposite-owner review of the composite close.
