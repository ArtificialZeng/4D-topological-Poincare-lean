# LEAD-CX-T81-FINAL

Status **DONE**. The final ideal-design theorem and its official audit passed. The original theorem `poincare_4d_topological` remains **INCOMPLETE**.

Scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_theorem81_final`.

## Delivered theorem

```lean
Poincare4D.IdealHandleModel.idealTheorem81_holds :
  Poincare4D.IdealHandleModel.idealTheorem81Target
```

The proof applies `idealTheorem81_of_annularMajorant` to `annularMajorant_holds`. Its module has exactly the requested imports `IdealTheorem81Conditional` and `AnnularMajorant`, followed by the theorem in the requested namespace. All geometric and admissibility quantifiers are exactly those of the frozen target. This completes the requested ideal-design result for link 4.

`REPORT.md` explains the space, decomposition, quotient, properness and relative majorant conclusions. It includes the exact Lean target from `IdealHandleTargets.lean`, lines 19–26, and the requested six-line account of the remaining chain. That copied target text was checked byte for byte against those source lines.

## Official receipts and failure counts

Commands were `python3 environment/build.py IdealTheorem81` and then `python3 environment/build.py AuditIdealTheorem81`, run from this scope. Both passed on attempt 001. The prepared environment and runners were used unchanged, under the 240-second / 8-GiB caps.

| Module and receipt stem | Exit | Lines | Failed official builds | Failed probes | Peak RSS KiB | Source SHA-256 |
|---|---:|---:|---:|---:|---:|---|
| `AuditIdealTheorem81-001` | 0 | 58 | 0 | 0 | 4002864 | `43dd6d2c4f4a4e9aced5f829430332c54486733579b398a52594e564c9db352e` |
| `IdealTheorem81-001` | 0 | 9 | 0 | 0 | 3779424 | `589247b69096213b1cd5f3d2e71d213441aa8cfbaf0a483c2527e58b665565fb` |

There are 67 source lines in total, including imports and blank lines. Failed builds, failed probes and watchdog kills each count 0. Every official source, snapshot, object, log and environment hash was recomputed and matches its receipt. The before/after source hashes in each receipt agree.

## Audit result

The gate checks the exact theorem type against `mkConst` of `Poincare4D.IdealHandleModel.idealTheorem81Target` and requires its origin to be `IdealHandleTargets`. It enumerates every constant in `IdealTheorem81`, including generated auxiliaries, and checks safety and transitive axioms. The enumeration has one constant, whose axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

The dependency traversal follows all owned auxiliary bodies and verifies consumption and origin of both required inputs.

| Required dependency | Origin module |
|---|---|
| `Poincare4D.IdealHandleModel.idealTheorem81_of_annularMajorant` | `IdealTheorem81Conditional` |
| `Poincare4D.IdealHandleModel.annularMajorant_holds` | `AnnularMajorant` |

The official gate printed the exact required line.

```text
IDEAL_THEOREM81_EXACT_TYPE_STD3_CONSUMES_PASS
```

## Probe ledger

The lead's prepared run 001 is preserved. The prescribed repeat import probe was run first for this task as 002. Audit development used run 003. All passed using the supplied command `python3 dev/probe/run.py dev/probe/X.lean [X.olean]`.

| Run | Origin | Exit | Watchdog kill |
|---|---|---:|---|
| `001-Imp` | lead preparation | 0 | None |
| `002-Imp` | this task | 0 | None |
| `003-AuditIdealTheorem81` | this task | 0 | None |

## Scope record

All writes stayed inside this assigned scope. Git mutations, installations, configuration/environment edits and sub-agent calls each count 0. The frozen handle-source manifest passed both integrity checks. The brief's import, type and dependency assertions all held. Every requested deliverable has been checked.

The report records the actual Casson design, 4D heightwise branch comparison, common quotient, β side, collar-normalization alternative and §10 threading/return as the corresponding further links from the supplied review. The original theorem remains INCOMPLETE.

## SHA-256 file ledger

The table hashes every payload file except `HANDOFF.md` and `SHA256SUMS`. The manifest `SHA256SUMS` hashes every other file, including this handoff, and excludes itself to avoid a circular digest. The concrete hash of this handoff appears in that manifest. Run `shasum -a 256 -c SHA256SUMS` from this scope to verify the full payload.

| File | SHA-256 |
|---|---|
| `REPORT.md` | `cd0297e8c374c96d91f6bae8aed8d265085f86da5ce4c25fe03c36f2592ad6b7` |
| `build/AuditIdealTheorem81-001.json` | `c39513e3ce6cf1a851e5f3f5de2edcb46cafce8f82d93ba5050ad12ed67c138c` |
| `build/AuditIdealTheorem81-001.log` | `7a409f3fc20e313af9f4cf5b674ae9634211feb834ec2c70b102336cd6d17e13` |
| `build/AuditIdealTheorem81-001.source.lean.txt` | `43dd6d2c4f4a4e9aced5f829430332c54486733579b398a52594e564c9db352e` |
| `build/IdealTheorem81-001.json` | `e3ff52bae1ba0f78c372818f99f10a6c4af02738f8293929850bb9d3e41a2d54` |
| `build/IdealTheorem81-001.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `build/IdealTheorem81-001.source.lean.txt` | `589247b69096213b1cd5f3d2e71d213441aa8cfbaf0a483c2527e58b665565fb` |
| `dev/probe/AuditIdealTheorem81.lean` | `43dd6d2c4f4a4e9aced5f829430332c54486733579b398a52594e564c9db352e` |
| `dev/probe/Imp.lean` | `e42b6ecf11aa9136c8631ab234c995bc262ec5e92a7aeed000204dce1cf4e809` |
| `dev/probe/objs/AuditIdealTheorem81.olean` | `b491573d092f46eea6155b8ac5bcbf5258d204b70ab0a2f9a0ed6e10108cb13c` |
| `dev/probe/run.py` | `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5` |
| `dev/probe/runs/001-Imp/Imp.lean.txt` | `e42b6ecf11aa9136c8631ab234c995bc262ec5e92a7aeed000204dce1cf4e809` |
| `dev/probe/runs/001-Imp/log.txt` | `add4a4b10ccf6e628b21f05d4d79ce89028a173bdd676b5b27a8dcf78867fa81` |
| `dev/probe/runs/002-Imp/Imp.lean.txt` | `e42b6ecf11aa9136c8631ab234c995bc262ec5e92a7aeed000204dce1cf4e809` |
| `dev/probe/runs/002-Imp/log.txt` | `f3fbaaabd6345982bb9fb4b54e0aa4177110d5ea8b8bc57d5755c67518eb94e6` |
| `dev/probe/runs/003-AuditIdealTheorem81/AuditIdealTheorem81.lean.txt` | `43dd6d2c4f4a4e9aced5f829430332c54486733579b398a52594e564c9db352e` |
| `dev/probe/runs/003-AuditIdealTheorem81/log.txt` | `6b21ddadc06d84d69fb2b4939d7e5fc68af8c1bdd869fa6de011fe6303cb73fe` |
| `environment/build.py` | `d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434` |
| `environment/environment.json` | `052a404186d7027de0f380bc785801e8b3496ed5f34a6cb8db307dc5580c9a00` |
| `objects/AuditIdealTheorem81.olean` | `b491573d092f46eea6155b8ac5bcbf5258d204b70ab0a2f9a0ed6e10108cb13c` |
| `objects/IdealTheorem81.olean` | `fde57ccac7006c96e90091b225e807816ad87e251cdf6be6d1f87442a90cbeeb` |
| `source/AuditIdealTheorem81.lean` | `43dd6d2c4f4a4e9aced5f829430332c54486733579b398a52594e564c9db352e` |
| `source/IdealTheorem81.lean` | `589247b69096213b1cd5f3d2e71d213441aa8cfbaf0a483c2527e58b665565fb` |
